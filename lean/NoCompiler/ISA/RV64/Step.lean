import NoCompiler.ISA.RV64.Env
import NoCompiler.Shared.Mem
import NoCompiler.Core.Reach

/-
Two step relations and the predicate proofs are stated with.

`HwStep` is the machine: fetch the word at pc from memory, decode, execute
(NoCompiler/Machine.lean) or hand to the kernel (NoCompiler/Env.lean). It is the relation
the theorems in NoCompiler/Adequacy.lean are about.

`Step c P` is what a proof steps through. It differs from `HwStep` in two
ways, both of which make it smaller:

* the instruction comes from the code image `c` (the `.text` bytes of the
  binary), not from memory, so a proof does not carry the code around in its
  memory assertions;
* every load, store and syscall buffer has to lie in the permission `P`.

`Reach c P D Q s` says: every execution from `s` reaches a state satisfying
`Q`, and until it does it stays in the code region `D`, never faults, never
reaches an instruction outside the profile, and only touches memory `P`
allows. It is inductive, so every execution is finite: termination is part
of every result. `Exec` is `Reach` stopped at the first exit from `D`, which
is how a function's return is observed.
-/
namespace NoCompiler

/-! ## Regions and permissions -/

/-- Regions and permissions are the shared 64-bit ones (`NoCompiler/Shared/Mem.lean`). -/
abbrev Region := Shared.Region 64
abbrev Perm := Shared.Perm 64

/-- Everything; what the hardware allows a user process, as far as nocompiler models it. -/
abbrev Perm.top : Perm := Shared.Perm.top 64

/-- What an instruction at state `s` needs from the permission. -/
def SysOk (P : Perm) (s : State) : Prop :=
  (s.reg Reg.a7 = sysWrite → P.canRead (s.reg Reg.a1) (s.reg Reg.a2).toNat) ∧
  (s.reg Reg.a7 = sysRead → P.canWrite (s.reg Reg.a1) (s.reg Reg.a2).toNat)

def InstrOk (P : Perm) : Instr → State → Prop
  | .load op _ rs1 off, s => P.canRead (ea s rs1 off) op.width
  | .store op rs1 _ off, s => P.canWrite (ea s rs1 off) op.width
  | .ecall, s => SysOk P s
  | _, _ => True

theorem InstrOk.mono {P Q : Perm} (h : P.le Q) : ∀ {i s}, InstrOk P i s → InstrOk Q i s
  | .load .., _, hi => Shared.Perm.canRead_mono h hi
  | .store .., _, hi => Shared.Perm.canWrite_mono h hi
  | .ecall, _, ⟨hw, hr⟩ =>
    ⟨fun e => Shared.Perm.canRead_mono h (hw e), fun e => Shared.Perm.canWrite_mono h (hr e)⟩
  | .lui .., _, _ | .auipc .., _, _ | .jal .., _, _ | .jalr .., _, _ | .branch .., _, _
  | .iop .., _, _ | .addiw .., _, _ | .shift .., _, _ | .shiftw .., _, _ | .rop .., _, _
  | .rwop .., _, _ | .uop .., _, _ | .unimp, _, _ => trivial

/-! ## The code image -/

/-- The `.text` of a binary: 32-bit words from `base`. -/
structure Code where
  base : Word
  words : Array (BitVec 32)

namespace Code
def fetch (c : Code) (pc : Word) : Option (BitVec 32) :=
  let off := (pc - c.base).toNat
  if off % 4 = 0 then c.words[off / 4]? else none

def instr (c : Code) (pc : Word) : Option Instr := (c.fetch pc).bind decode

/-- `x` is one of the code bytes. -/
def mem (c : Code) (x : Word) : Prop := (x - c.base).toNat < 4 * c.words.size

/-- Memory holds the image: what the loader establishes before the first
    instruction runs. -/
def Loaded (c : Code) (m : Word → Byte) : Prop :=
  ∀ pc w, c.fetch pc = some w → (read32 m pc).setWidth 32 = w
end Code

/-! ## Step relations -/

def fetchMem (m : Word → Byte) (pc : Word) : BitVec 32 := (read32 m pc).setWidth 32

/-- The machine. -/
inductive HwStep : State → State → Prop
  | exec {s s' : State} {i : Instr} :
      s.exit = none → aligned s.pc 4 → decode (fetchMem s.mem s.pc) = some i →
      exec i s = some s' → HwStep s s'
  | sys {s s' : State} :
      s.exit = none → aligned s.pc 4 → decode (fetchMem s.mem s.pc) = some .ecall →
      Sys s s' → HwStep s s'

/-- What proofs step through: instructions from the image, accesses within `P`. -/
inductive Step (c : Code) (P : Perm) : State → State → Prop
  | exec {s s' : State} {i : Instr} :
      s.exit = none → c.instr s.pc = some i → InstrOk P i s → exec i s = some s' → Step c P s s'
  | sys {s s' : State} :
      s.exit = none → c.instr s.pc = some .ecall → SysOk P s → Sys s s' → Step c P s s'

theorem exec_ecall (s : State) : exec .ecall s = none := by unfold exec; rfl

/-- `unimp` has no step: the process dies there (SIGILL). -/
theorem exec_unimp (s : State) : exec .unimp s = none := by unfold exec; rfl

/-- The instruction at `s` is allowed by `P` whenever some `P`-step exists. -/
theorem Step.instrOk {c P s s'} (h : Step c P s s') :
    ∃ i, c.instr s.pc = some i ∧ InstrOk P i s ∧ s.exit = none := by
  cases h with
  | exec he hi hok _ => exact ⟨_, hi, hok, he⟩
  | sys he hi hok _ => exact ⟨_, hi, hok, he⟩

/-- Steps under a larger permission are steps under any permission that
    already allows the instruction at `s`. -/
theorem Step.restrict {c P Q s s₁ s'} (h : Step c P s s₁) (h' : Step c Q s s') : Step c P s s' := by
  obtain ⟨i, hi, hok, _⟩ := h.instrOk
  cases h' with
  | exec he hi' _ hx => rw [hi] at hi'; cases hi'; exact .exec he hi hok hx
  | sys he hi' _ hy => rw [hi] at hi'; cases hi'; exact .sys he hi hok hy

theorem Step.mono {c P Q s s'} (hle : P.le Q) (h : Step c P s s') : Step c Q s s' := by
  cases h with
  | exec he hi hok hx => exact .exec he hi (InstrOk.mono hle hok) hx
  | sys he hi hok hy =>
    exact .sys he hi (InstrOk.mono (i := .ecall) hle hok) hy

/-! ## Reach and Exec -/

/-- A code region, as a list of (start, length in bytes) ranges (`Shared.Dom`). Decidable,
    so `D pc` for a concrete pc is settled by `decide`. -/
abbrev Dom := Shared.Dom 64

/-- Every run from `s` stays in `D` (by pc), takes steps allowed by `P`, never gets stuck there,
    terminates, and stops where `Q` holds: the shared `Core.Reach` over `Step c P` with the
    region `D.mem s.pc`. Its constructors are `Core.Reach.done` and `Core.Reach.step`. -/
abbrev Reach (c : Code) (P : Perm) (D : Dom) (Q : State → Prop) : State → Prop :=
  Core.Reach (Step c P) (fun s => D.mem s.pc) Q

/-- Left the region, or ended the process. -/
def Final (D : Dom) (s : State) : Prop := ¬ D.mem s.pc ∨ s.exit ≠ none

/-- Run inside `D` until the first state outside it (or exit); `Q` holds there. -/
def Exec (c : Code) (P : Perm) (D : Dom) (Q : State → Prop) (s : State) : Prop :=
  Reach c P D (fun s => Final D s ∧ Q s) s

namespace Reach
variable {c : Code} {P : Perm} {D : Dom}

theorem mono {Q Q' : State → Prop} (hq : ∀ s, Q s → Q' s) {s} (h : Reach c P D Q s) :
    Reach c P D Q' s :=
  Core.Reach.mono hq h

/-- Sequential composition, possibly into a larger region and permission:
    the rule for calls as well as for straight-line code. -/
theorem bind {P₁ P₂ : Perm} {D₁ D₂ : Dom} {Q₁ Q₂ : State → Prop} {s}
    (h : Reach c P₁ D₁ Q₁ s) (hP : P₁.le P₂) (hD : D₁.sub D₂)
    (k : ∀ s', Q₁ s' → Reach c P₂ D₂ Q₂ s') : Reach c P₂ D₂ Q₂ s :=
  Core.Reach.trans
    (Core.Reach.lift h (fun _ hd => hD _ hd) (fun _ _ h' => h'.mono hP)
      (fun _ _ _ ⟨_, h₁⟩ h' => h₁.restrict h'))
    k

theorem trans {Q₁ Q₂ : State → Prop} {s} (h : Reach c P D Q₁ s)
    (k : ∀ s', Q₁ s' → Reach c P D Q₂ s') : Reach c P D Q₂ s :=
  Core.Reach.trans h k

/-- Carry an invariant of every step into the goal. -/
theorem inv {Q I : State → Prop} (hI : ∀ u u', I u → Step c P u u' → I u') {s}
    (h : Reach c P D Q s) (hs : I s) : Reach c P D (fun u => Q u ∧ I u) s := by
  induction h with
  | done hq => exact .done ⟨hq, hs⟩
  | step hd hex _ ih => exact .step hd hex (fun s' h' => ih s' h' (hI _ _ hs h'))

/-- The loop rule: an invariant `I` at the loop head and a measure `μ` that
    every trip around the loop decreases. -/
theorem loop {Q : State → Prop} (I : State → Prop) (μ : State → Nat)
    (body : ∀ s, I s → Reach c P D (fun s' => Q s' ∨ (I s' ∧ μ s' < μ s)) s) :
    ∀ s, I s → Reach c P D Q s := by
  intro s hs
  induction hm : μ s using Nat.strongRecOn generalizing s with
  | _ n ih =>
    refine trans (body s hs) ?_
    rintro s' (hq | ⟨hi, hlt⟩)
    · exact .done hq
    · exact ih _ (hm ▸ hlt) s' hi rfl

/-- One state of `Option State` reaches `Q`; `none` (a fault) never does. -/
def opt (c : Code) (P : Perm) (D : Dom) (Q : State → Prop) : Option State → Prop
  | none => False
  | some s => Reach c P D Q s

@[simp] theorem opt_some {Q s} : opt c P D Q (some s) = Reach c P D Q s := rfl
@[simp] theorem opt_none {Q} : opt c P D Q none = False := rfl

-- Never unfolded by unification: a goal `opt .. (exec i s)` with a symbolic
-- state would otherwise be reduced through `exec` into Nat arithmetic.
attribute [irreducible] opt

/-- Step over one instruction other than ECALL. -/
theorem exec_step {Q : State → Prop} {s : State} {i : Instr}
    (hd : D.mem s.pc) (hx : s.exit = none) (hi : c.instr s.pc = some i) (hok : InstrOk P i s)
    (h : opt c P D Q (exec i s)) : Reach c P D Q s := by
  cases hxs : exec i s with
  | none => rw [hxs, opt_none] at h; exact h.elim
  | some s₁ =>
    rw [hxs, opt_some] at h
    refine .step hd ⟨s₁, .exec hx hi hok hxs⟩ (fun s' h' => ?_)
    cases h' with
    | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; rw [hxs] at hx'; cases hx'; exact h
    | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd hxs (by simp [exec_ecall])

/-- Step over an ECALL: every outcome the environment allows has to reach `Q`. -/
theorem sys_step {Q : State → Prop} {s : State}
    (hd : D.mem s.pc) (hx : s.exit = none) (hi : c.instr s.pc = some .ecall) (hok : SysOk P s)
    (hex : ∃ s', Sys s s') (h : ∀ s', Sys s s' → Reach c P D Q s') : Reach c P D Q s := by
  obtain ⟨s₁, h₁⟩ := hex
  refine .step hd ⟨s₁, .sys hx hi hok h₁⟩ (fun s' h' => ?_)
  cases h' with
  | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; simp [exec_ecall] at hx'
  | sys _ _ _ hy => exact h _ hy

end Reach

namespace Exec
variable {c : Code} {P : Perm} {D : Dom}

theorem mono {Q Q' : State → Prop} (hq : ∀ s, Q s → Q' s) {s} (h : Exec c P D Q s) :
    Exec c P D Q' s := Reach.mono (fun _ ⟨hf, h⟩ => ⟨hf, hq _ h⟩) h

/-- A final state satisfying `Q` ends the run. -/
theorem final {Q : State → Prop} {s} (hf : Final D s) (hq : Q s) : Exec c P D Q s :=
  .done ⟨hf, hq⟩

end Exec

end NoCompiler
