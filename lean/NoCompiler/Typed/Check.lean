import NoCompiler.Typed.Ecall

/-
The type checker, part 2: the rules for each instruction, frames, returns, the whole function.
-/
namespace NoCompiler.Typed

namespace Fn
variable (f : Fn)

/-- The type after a register-writing instruction other than a load. -/
def arith (S : STy) (i : Instr) : Option STy :=
  let x := f.freshAt S
  let r := S.reg
  match i with
  | .lui rd imm => some (S.setReg rd (some (.lit (imm.toInt * 4096))))
  | .iop .addi rd rs imm =>
    some (match r rs with
      | some e => S.setReg rd (some (e.add (.lit imm.toInt)))
      | none => anyWord S rd x)
  | .rop .add rd a b =>
    some (match r a, r b with
      | some e1, some e2 => S.setReg rd (some (e1.add e2))
      | _, _ => anyWord S rd x)
  | .rop .sub rd a b =>
    some (match r a, r b with
      | some e1, some e2 => S.setReg rd (some (e1.sub e2))
      | _, _ => anyWord S rd x)
  | .shift .slli rd rs sh =>
    some (match r rs with
      | some e => S.setReg rd (some (e.smul (2 ^ sh.toNat)))
      | none => anyWord S rd x)
  | .rop .sh1add rd a b | .rop .sh2add rd a b | .rop .sh3add rd a b =>
    let n : Nat := match i with | .rop .sh1add .. => 1 | .rop .sh2add .. => 2 | _ => 3
    some (match r a, r b with
      | some e1, some e2 => S.setReg rd (some ((e1.smul (2 ^ n)).add e2))
      | _, _ => anyWord S rd x)
  | .rop .mul rd a b =>
    some (match r a, r b with
      | some e1, some ⟨c, []⟩ => S.setReg rd (some (e1.smul c))
      | some ⟨c, []⟩, some e2 => S.setReg rd (some (e2.smul c))
      | _, _ => anyWord S rd x)
  | .iop .andi rd rs imm =>
    -- a single bit `2^k` (k ≥ 1) and a negative mask go to `arithExt` (agent U's rules)
    if 0 ≤ imm.toInt ∧
        ((List.range 12).any fun k => 1 ≤ k && imm.signExtend 64 == BitVec.twoPow 64 k) = false then
      -- with a mask `c = 2^k − 1`, also `e ≡ x (mod 2^k)` (the note's table), and the
      -- quotient named: `e = 2^k·q + x` with `q = x + 1` (so a record that names it matches)
      let mask : List Constr :=
        match r rs with
        | some e =>
          match (List.range 13).find? (fun k => imm.toInt == 2 ^ k - 1) with
          | some k => [.dvd (2 ^ k) (e.sub (.var x)),
                       .eq e (((IExpr.var (x + 1)).smul (2 ^ k)).add (.var x))] ++
            -- on an xor result: its zero test, from a fact `2^k ∣ y ⇔ 2^k ∣ a − b` (U)
            (match e.asVar with
             | some y => ((S.facts.filterMap (xorBitOf k y)).take 1).map (xorZeroFact x k)
             | none => [])
          | none => []
        | none => []
      some ((S.setReg rd (some (.var x))).addFacts
        ([.le (.lit 0) (.var x), .le (.var x) (.lit imm.toInt)] ++ mask))
    else f.arithExt S i
  | .shift .srli rd rs sh =>
    match r rs with
    | some e =>
      let (u, fs) := urep S (x + 2) e
      some ((S.setReg rd (some (.var x))).addFacts (fs ++
        [.eq u (((IExpr.var x).smul (2 ^ sh.toNat)).add (.var (x + 1))),
         .le (.lit 0) (.var (x + 1)), .lt (.var (x + 1)) (.lit (2 ^ sh.toNat)),
         .le (.lit 0) (.var x)]))
    | none => some (anyWord S rd x)
  -- 32-bit addition and subtraction: the sign-extended low word `x` (the note's table)
  | .addiw rd rs imm =>
    some (match r rs with
      | some e => word32 S rd x (e.add (.lit imm.toInt))
      | none => anyWord S rd x)
  | .rwop .addw rd a b =>
    some (match r a, r b with
      | some e1, some e2 => word32 S rd x (e1.add e2)
      | _, _ => anyWord S rd x)
  | .rwop .subw rd a b =>
    some (match r a, r b with
      | some e1, some e2 => word32 S rd x (e1.sub e2)
      | _, _ => anyWord S rd x)
  -- every other instruction: the rules of ArithExt.lean (by default a fresh word)
  | _ => f.arithExt S i

def ldWidth : LdOp → Nat := LdOp.width

/-- The range of a loaded value (sign or zero extension). -/
def ldRange (x : Var) : LdOp → List Constr
  | .lbu => [.le (.lit 0) (.var x), .lt (.var x) (.lit 256)]
  | .lhu => [.le (.lit 0) (.var x), .lt (.var x) (.lit 65536)]
  | .lwu => [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 32))]
  | .ld => [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64))]
  | .lb => [.le (.lit (-128)) (.var x), .lt (.var x) (.lit 128)]
  | .lh => [.le (.lit (-32768)) (.var x), .lt (.var x) (.lit 32768)]
  | .lw => [.le (.lit (-2 ^ 31)) (.var x), .lt (.var x) (.lit (2 ^ 31))]

/-- The access `[a, a + w)` lies in the capability and is aligned. -/
def inCap (S : STy) (a : IExpr) (w : Nat) (c : HCap) (needRw : Bool) : Bool :=
  match c.cap.kind with
  | .bytes b =>
    (!needRw || b.mode == .rw) && S.ent c.cap.guard &&
    S.ent (.and (.le b.base a) (.and (.le (a.add (.lit w)) (b.base.add b.len)) (.dvd w a)))
  | .token _ => false

/-- The constant offset of `a` from the capability's start, when Ψ fixes it. -/
def constOff (a base : IExpr) : Option Nat :=
  match (a.sub base).toLin with
  | ⟨c, []⟩ => if 0 ≤ c then some c.toNat else none
  | _ => none

/-- The address of an access `off(rs)` of `w` bytes and the capability it lies in: first as
    `e_rs + off`; failing that, as its unsigned representative `u(e_rs + off)`, whose
    facts are added to the type. -/
def addr (S : STy) (rs : Reg) (off : BitVec 12) (w : Nat) (needRw : Bool) :
    Option (STy × IExpr × HCap) := do
  let e ← S.reg rs
  let a := e.add (.lit off.toInt)
  match S.caps.find? (fun c => inCap S a w c needRw) with
  | some c => pure (S, a, c)
  | none =>
    let (u, fs) := urep S (f.freshAt S) a
    let S1 := S.addFacts fs
    let c ← S1.caps.find? (fun c => inCap S1 u w c needRw)
    pure (S1, u, c)

/-- The value of a byte field at address `a` in any unguarded held capability, `a` a
    constant offset from its start. -/
def byteAt (S : STy) (a : IExpr) : Option IExpr :=
  S.caps.findSome? fun c =>
    match c.cap.guard, c.cap.kind with
    | .tt, .bytes b =>
      (constOff a b.base).bind fun k => (b.fields.find? (fun g => g.off == k && g.byte)).map (·.ty)
    | _, _ => none

/-- After `lbu` from a read-only capability at a constant offset `k`, the byte there is the
    loaded value: the capability gains the byte field `k: u8(x)`. -/
def addByte (S : STy) (op : LdOp) (c : HCap) (a : IExpr) (x : Var) : STy :=
  match op, c.cap.kind with
  | .lbu, .bytes b =>
    if b.mode == .ro then
      match constOff a b.base with
      | some k =>
        let b' := { b with fields := { off := k, ty := .var x, byte := true } :: b.fields }
        { S with caps := S.caps.map fun d =>
            if d.id == c.id then { d with cap := { d.cap with kind := .bytes b' } } else d }
      | none => S
    else S
  | _, _ => S

def load (S : STy) (op : LdOp) (rd rs : Reg) (off : BitVec 12) : Option STy := do
  let (S1, a, c) ← f.addr S rs off op.width false
  let x := f.freshAt S1
  let fieldTy : Option IExpr :=
    match op, c.cap.kind with
    | .ld, .bytes b =>
      (constOff a b.base).bind fun k => (b.fields.find? (fun g => g.off == k && !g.byte)).map (·.ty)
    | .lbu, _ => byteAt S1 a
    | _, _ => none
  match fieldTy with
  | some t => pure (S1.setReg rd (some t))
  | none => pure (addByte ((S1.setReg rd (some (.var x))).addFacts (ldRange x op)) op c a x)

/-- Fields of `b` that the store to `[a, a + w)` may change are dropped; an 8-byte store at
    a constant offset replaces the field there. -/
def storeFields (S : STy) (b : BytesCap) (a : IExpr) (w : Nat) (v : Option IExpr) : List Field :=
  let keep := b.fields.filter fun g =>
    S.ent (.or (.le (a.add (.lit w)) (b.base.add (.lit g.off)))
               (.le ((b.base.add (.lit g.off)).add (.lit 8)) a))
  match w, constOff a b.base, v with
  | 8, some k, some t => { off := k, ty := t } :: keep.filter (·.off != k)
  | _, _, _ => keep

def store (S : STy) (op : StOp) (rs1 rs2 : Reg) (off : BitVec 12) : Option STy := do
  let (S1, a, c) ← f.addr S rs1 off op.width true
  match c.cap.kind with
  | .bytes b =>
    let b' := { b with fields := storeFields S1 b a op.width (S1.reg rs2) }
    pure { S1 with caps := S1.caps.map fun d =>
      if d.id == c.id then { d with cap := { d.cap with kind := .bytes b' } } else d }
  | .token _ => none

/-- Branch facts on the taken and fall-through edges. -/
def branchFacts (S : STy) (op : BrOp) (e1 e2 : IExpr) : List Constr × List Constr :=
  let x := f.freshAt S
  match op with
  | .beq => ([Constr.eqMod e1 e2], [.not (Constr.eqMod e1 e2)])
  | .bne => ([.not (Constr.eqMod e1 e2)], [Constr.eqMod e1 e2])
  | .bltu | .bgeu =>
    let (u1, f1) := urep S x e1
    let (u2, f2) := urep S (x + 1) e2
    let lt := Constr.lt u1 u2
    let ge := Constr.le u2 u1
    if op == .bltu then (f1 ++ f2 ++ [lt], f1 ++ f2 ++ [ge]) else (f1 ++ f2 ++ [ge], f1 ++ f2 ++ [lt])
  | .blt | .bge =>
    let (u1, f1) := srep S x e1
    let (u2, f2) := srep S (x + 1) e2
    let lt := Constr.lt u1 u2
    let ge := Constr.le u2 u1
    if op == .blt then (f1 ++ f2 ++ [lt], f1 ++ f2 ++ [ge]) else (f1 ++ f2 ++ [ge], f1 ++ f2 ++ [lt])

/-- The target of a jump or branch at `k` with byte offset `off`. -/
def target (k : Nat) (off : Int) : Option Nat :=
  if off % 4 = 0 && 0 ≤ (k : Int) + off / 4 then some ((k : Int) + off / 4).toNat else none

/-- Held capabilities for the `give` clauses: each one exclusive, not the one returned for a
    borrow, distinct from the others (`used`), and covering the given one. -/
def giveFrom (S : STy) (θ : Subst) : List Cap → List Nat → Option (List HCap)
  | [], _ => some []
  | gc :: gs, used =>
    match S.caps.find? (fun c => !used.contains c.id && !(c.origin.any (· < f.sig.borrow.length)) &&
        c.cap.exclusive && S.capSub θ c { id := c.id, origin := c.origin, cap := gc }) with
    | none => none
    | some c => (giveFrom S θ gs (c.id :: used)).map (c :: ·)

/-- The return check, under an instantiation of the `out` variables. -/
def retOkOn (rs : List Reg) (S : STy) (θ : Subst) : Bool :=
  let σ := f.sig
  rs.all (fun r => match S.reg r, f.regVar.lookup r with
    | some e, some x => S.entEqMod e (.var x)
    | _, _ => false) &&
  θ.all (fun p => σ.outVars.contains p.1) &&
  S.sub θ { regs := σ.outRegs, facts := [σ.post] } &&
  ((σ.give.isEmpty && σ.borrow.all fun b => match b.cap.kind with | .bytes _ => true | .token _ => false) ||
    (decide (S.depth = 0) && (f.giveFrom S θ σ.give []).isSome)) &&
  σ.borrow.zipIdx.all fun (b, i) =>
    S.caps.any fun c => c.origin == some i && S.capSub θ c { id := c.id, origin := some i, cap := b.exitCap }

/-- The return check. -/
def retOk (S : STy) (θ : Subst) : Bool := f.retOkOn keptRegs S θ

def retWitness (S : STy) : Subst :=
  let caps := f.sig.borrow.zipIdx.filterMap fun (borrow, index) =>
    (S.caps.find? (·.origin == some index)).map fun source =>
      { source with cap := borrow.exitCap }
  S.instantiate { regs := f.sig.outRegs, facts := [f.sig.post], caps } f.sig.outVars

def ret (S : STy) : Bool :=
  f.retOk S (f.retWitness S)

/-- A branch direction no run takes: the type before the branch refutes one of the
    direction's facts. Its edge needs no check (the target's type may mention values
    that exist only on the other paths into it). -/
def deadDir (S : STy) (ps : List Constr) : Bool := ps.any fun p => S.ent (.not p)

def branchOk (k : Nat) (S : STy) (op : BrOp) (rs1 rs2 : Reg) (off : BitVec 13) : Bool :=
  match target k off.toInt with
  | none => false
  | some k' =>
    match S.reg rs1, S.reg rs2 with
    | some e1, some e2 =>
      (deadDir S (f.branchFacts S op e1 e2).1 ||
          f.edge (some k) (S.addFacts (f.branchFacts S op e1 e2).1) k') &&
        (deadDir S (f.branchFacts S op e1 e2).2 ||
          f.edge (some k) (S.addFacts (f.branchFacts S op e1 e2).2) (k + 1))
    | _, _ => f.edge (some k) S k' && f.edge (some k) S (k + 1)

def jalOk (k : Nat) (S : STy) (off : BitVec 21) : Bool :=
  match target k off.toInt with
  | some k' => f.edge (some k) S k'
  | none => false

/-- The frame slot of an access `off(sp)` inside the frame, if it is one. -/
def slotAt (S : STy) (rs : Reg) (off : BitVec 12) : Option Nat :=
  match f.frame with
  | some F =>
    if rs == 2 && S.depth == F.size && F.size != 0 && 0 ≤ off.toInt && F.slots.contains off.toInt.toNat
    then some off.toInt.toNat else none
  | none => none

def loadOk (k : Nat) (S : STy) (op : LdOp) (rd rs : Reg) (off : BitVec 12) : Bool :=
  rd != 2 && match op, f.slotAt S rs off with
    | .ld, some j => f.edge (some k) (S.setReg rd (S.slots.lookup j)) (k + 1)
    | _, _ => match f.load S op rd rs off with
      | some S' => f.edge (some k) S' (k + 1)
      | none => false

def storeOk (k : Nat) (S : STy) (op : StOp) (rs1 rs2 : Reg) (off : BitVec 12) : Bool :=
  match op, f.slotAt S rs1 off with
  | .sd, some j =>
    f.edge (some k) { S with slots := (match S.reg rs2 with
      | some e => [(j, e)]
      | none => []) ++ S.slots.filter (·.1 != j) } (k + 1)
  | _, _ => match f.store S op rs1 rs2 off with
    | some S' => f.edge (some k) S' (k + 1)
    | none => false

/-- The prologue (Lemma 7 a): `sp` down by the frame size, a `rw` capability per
    address-taken range, with identities from the record at the next point when it has new
    ones. -/
def framePushNew (k : Nat) (S : STy) (F : Frame) (e : IExpr) : List HCap :=
  let newIds := match f.tyAt (k + 1) with
    | some S' => (S'.caps.filter (fun (c : HCap) => !S.caps.any (fun d => d.id == c.id))).map (fun (c : HCap) => c.id)
    | none => []
  let base := S.caps.foldr (fun (c : HCap) m => max (c.id + 1) m) 0
  F.addr.zipIdx.map fun (r, j) =>
    { id := newIds.getD j (base + j), origin := none,
      cap := { kind := .bytes { base := e.add (.lit ((r.1 : Int) - F.size)), len := .lit r.2,
                                mode := .rw } } }

def framePush (k : Nat) (S : STy) (F : Frame) (e : IExpr) : STy :=
  { S with
    regs := (2, e.add (.lit (-(F.size : Int)))) :: S.regs.filter (·.1 != 2)
    depth := F.size
    slots := []
    caps := S.caps ++ f.framePushNew k S F e }

/-- The capabilities the epilogue needs back: one per address-taken range, exactly. -/
def framePopCaps (S : STy) (F : Frame) (e : IExpr) : Option (List HCap) :=
  F.addr.mapM fun (o, l) => S.caps.find? fun c =>
    c.origin == none && c.cap.guard == .tt &&
    match c.cap.kind with
    | .bytes b => b.mode == .rw && S.ent (.eq b.base (e.add (.lit o))) && S.ent (.eq b.len (.lit l))
    | .token _ => false

/-- The epilogue (Lemma 7 b): the frame's capabilities and slots are dropped, `sp` back. -/
def framePop (S : STy) (F : Frame) (e : IExpr) (cs : List HCap) : STy :=
  { S with
    regs := (2, e.add (.lit F.size)) :: S.regs.filter (·.1 != 2)
    depth := 0
    slots := []
    caps := S.caps.filter fun c => !cs.any (·.id == c.id) }

def frameOk (k : Nat) (S : STy) (op : IOp) (rs : Reg) (imm : BitVec 12) : Bool :=
  op == .addi && rs == 2 &&
  match f.frame, S.reg 2 with
  | some F, some e =>
    if S.depth == 0 && F.size != 0 && imm.toInt == -(F.size : Int) then
      ((f.framePush k S F e).caps.map (·.id)).Nodup &&
      S.ent (.le (.lit F.size) e) && S.ent (.lt e (.lit (2 ^ 64))) &&
      f.edge (some k) (f.framePush k S F e) (k + 1)
    else if S.depth == F.size && F.size != 0 && imm.toInt == (F.size : Int) then
      match framePopCaps S F e with
      | some cs => (cs.map (·.id)).Nodup && f.edge (some k) (framePop S F e cs) (k + 1)
      | none => false
    else false
  | _, _ => false

/-- A register write; `sp` is written only by the frame rules (not yet supported). -/
def arithOk (k : Nat) (S : STy) (i : Instr) : Bool :=
  match writesReg i with
  | some rd => rd != 2 && match f.arith S i with
    | some S' => f.edge (some k) S' (k + 1)
    | none => false
  | none => false

/-! ### Calls (the note's 呼出し rule, Lemma 8) -/

/-- A constant the entry constraint fixes `y` to (a conjunct `y = c`), e.g. a static data
    symbol's linked address. -/
def pinned (y : Var) : Constr → Option Int
  | .eq a b =>
    -- `±y + c₁ = c₂`, either side
    let solve (e : IExpr) (c : Int) : Option Int :=
      if e.terms == [(1, y)] then some (c - e.const)
      else if e.terms == [(-1, y)] then some (e.const - c) else none
    if b.terms.isEmpty then solve a b.const
    else if a.terms.isEmpty then solve b a.const
    else none
  | .and p q => (pinned y p).orElse fun _ => pinned y q
  | _ => none

/-- The callee's parameters from the registers its `in` clause types by a bare parameter, or
    from its entry constraint when that fixes them. (Untrusted: the call rule checks the
    entry constraint under the result.) -/
def callInst0 (S : STy) (g : Sig) (y : Var) : Option IExpr :=
  match g.inRegs.find? (fun p => p.2.asVar == some y) with
  | some (r, _) => S.reg r
  | none => (pinned y g.pre).map IExpr.lit

/-- A parameter that is a byte field's bare value in a `borrow` clause takes the value of the
    held byte field at the same address, the clause's base instantiated from the registers.
    (Untrusted, as `callInst0`.) -/
def fieldInst (S : STy) (g : Sig) (y : Var) : Option IExpr :=
  let θ0 : Subst := g.params.filterMap fun z => (callInst0 S g z).map (z, ·)
  g.borrow.findSome? fun bc =>
    match bc.cap.kind with
    | .bytes b => b.fields.findSome? fun fl =>
        if fl.byte && fl.ty.asVar == some y then
          byteAt S ((b.base.subst θ0).add (.lit (fl.off : Int)))
        else none
    | .token _ => none

def callInst (S : STy) (g : Sig) : Option Subst :=
  g.params.mapM fun y =>
    match callInst0 S g y with
    | some e => some (y, e)
    | none => (fieldInst S g y).map fun e => (y, e)

/-- The held capability a `borrow` clause is lent from: a byte capability, `rw` for a `rw`
    clause, whose range contains the clause's range of nonnegative length. -/
def lendFrom (S : STy) (b : BytesCap) : Option HCap :=
  S.caps.find? fun c =>
    S.ent c.cap.guard &&
    match c.cap.kind with
    | .bytes h => (b.mode == .ro || h.mode == .rw) &&
        S.ent (.and (.le h.base b.base) (.and (.le (b.base.add b.len) (h.base.add h.len))
          (.le (.lit 0) b.len))) &&
        -- a `heap` clause takes a whole allocation unit
        (!b.heap || (h.heap && S.ent (.and (.eq h.base b.base) (.eq h.len b.len))))
    | .token _ => false

/-- The clause's fields (its offsets, types in the callee's parameters) are fields of the held
    capability at the same address with an equal type, inside the lent length. -/
def fieldsLent (S : STy) (θ : Subst) (b : BytesCap) (c : HCap) : Bool :=
  b.fields.all fun fl =>
    S.ent (.le (.lit ((fl.off : Int) + fl.width)) b.len) &&
    match c.cap.kind with
    | .bytes h => h.fields.any fun fh =>
        fh.byte == fl.byte &&
        S.ent (.eq (h.base.add (.lit (fh.off : Int))) (b.base.add (.lit (fl.off : Int)))) &&
        -- a byte field is an exact integer
        (if fl.byte then S.ent (.eq fh.ty (fl.ty.subst θ)) else S.entEqMod fh.ty (fl.ty.subst θ))
    | .token _ => false

/-- The held token a token clause is lent from: one of the same name, without a guard. -/
def lendTok (S : STy) (t : String) : Option HCap :=
  S.caps.find? fun c => c.cap.kind == .token t && c.cap.guard == .tt

/-- What stands for a token clause in `lends`: an empty `rw` range (the token is lent
    exclusively; its footprint is the held token's). -/
def tokSlot : BytesCap := { base := .lit 0, len := .lit 0, mode := .rw }

/-- The token names among a signature's clauses. -/
def _root_.NoCompiler.Typed.Sig.tokNames (g : Sig) : List String :=
  g.entryCaps.filterMap fun c => match c.kind with | .token t => some t | .bytes _ => none

/-- The token names among a signature's `give` clauses. -/
def _root_.NoCompiler.Typed.Sig.giveToks (g : Sig) : List String :=
  g.give.filterMap fun c => match c.kind with | .token t => some t | .bytes _ => none

/-- The tokens at a call: each name lent is held by exactly one capability (its footprint
    changes with the call), and a name given back is held by none but a lent one. -/
def tokHeldOk (S : STy) (g : Sig) : Bool :=
  (g.tokNames.all fun t => (S.caps.filter fun c => c.cap.kind == .token t).length == 1) &&
  (g.giveToks.all fun t => g.tokNames.contains t || (S.caps.filter fun c => c.cap.kind == .token t).isEmpty)

/-- The held capabilities at a call: the token conditions; no `take`
    clause is lent from a capability that came from one of this function's borrows (it must be
    given back); and every borrow of this function is still held, a byte borrow with its whole
    range. -/
def callHeldOk (S : STy) (g : Sig) (ls : List (BytesCap × HCap)) : Bool :=
  tokHeldOk S g &&
  (ls.drop g.borrow.length).all (fun p => !(p.2.origin.any (· < f.sig.borrow.length))) &&
  (f.sig.borrow.zipIdx.all fun (b, i) => S.caps.any fun c =>
    c.origin == some i && S.ent c.cap.guard &&
    match c.cap.kind, b.cap.kind with
    | .bytes hb, .bytes xb => S.ent (.and (.eq hb.base xb.base) (.eq hb.len xb.len))
    | _, .token _ => true
    | _, _ => false)

/-- The callee's `borrow` and `take` clauses (instantiated) and the held capabilities they
    are lent from. -/
def lends (S : STy) (g : Sig) (θ : Subst) : Option (List (BytesCap × HCap)) :=
  g.entryCaps.mapM fun c =>
    match c.kind with
    | .bytes x =>
      let x' : BytesCap := { x with base := x.base.subst θ, len := x.len.subst θ }
      (lendFrom S x').bind fun c => if fieldsLent S θ x' c then some (x', c) else none
    | .token t => (lendTok S t).map fun c => (tokSlot, c)

/-- Two clauses lent from the same capability do not overlap if either is `rw`. -/
def lendsApart (S : STy) (ls : List (BytesCap × HCap)) : Bool :=
  ls.zipIdx.all fun (p, i) => ls.zipIdx.all fun (q, j) =>
    i == j || p.2.id != q.2.id || (p.1.mode == .ro && q.1.mode == .ro) ||
    S.ent (.or (.le (p.1.base.add p.1.len) q.1.base) (.le (q.1.base.add q.1.len) p.1.base))

/-- The field is outside every write loan taken from this capability. -/
def fieldOutsideLoans (S : STy) (ls : List (BytesCap × HCap)) (id : Nat)
    (held : BytesCap) (field : Field) : Bool :=
  let start := held.base.add (.lit field.off)
  ls.all fun (b, c) =>
    if c.id == id && b.mode == .rw then
      S.ent (.or (.le (b.base.add b.len) start) (.le (start.add (.lit 8)) b.base))
    else true

/-- Invalidate only fields that may overlap a write loan. -/
def clearLent (S : STy) (ls : List (BytesCap × HCap)) (c : HCap) : HCap :=
  if ls.any (fun p => p.2.id == c.id && p.1.mode == .rw) then
    match c.cap.kind with
    | .bytes h => { c with cap := { c.cap with kind := .bytes {
        h with fields := h.fields.filter (fieldOutsideLoans S ls c.id h) } } }
    | .token _ => c
  else c

/-- The constant offset of a guaranteed borrow within a held range. -/
def borrowFieldOffset (h : BytesCap) (c : Cap) : Option Nat :=
  match c.kind with
  | .bytes b => do
    if c.guard != .tt || b.fields.isEmpty then none else
      let offset ← constOff b.base h.base
      let _ ← constOff h.len (b.len.add (.lit (offset : Int)))
      some offset
  | .token _ => none

/-- Restore a returned field map at its offsets in the held range. -/
def restoreBorrowOne (out : Cap) (c : HCap) : HCap :=
  match c.cap.kind with
  | .token _ => c
  | .bytes h =>
    match out.kind, borrowFieldOffset h out with
    | .bytes b, some offset =>
      let fields := b.fields.map fun f => { f with off := offset + f.off }
      let old := h.fields.filter fun f => !fields.any (fun g => f.off == g.off)
      { c with cap := { c.cap with kind := .bytes { h with fields := fields ++ old } } }
    | _, _ => c

/-- Earlier borrow clauses take precedence at the same field offset. -/
def restoreBorrow (returned : List Cap) (c : HCap) : HCap :=
  returned.foldr restoreBorrowOne c

def afterBorrow (S : STy) (g : Sig) (ρ : Subst) (ls : List (BytesCap × HCap)) (c : HCap) : HCap :=
  restoreBorrow (g.borrow.map fun b => b.exitCap.subst ρ) (clearLent S ls c)

/-- The held capabilities `take` clauses are lent from: the callee keeps them. -/
def takenIds (g : Sig) (ls : List (BytesCap × HCap)) : List Nat :=
  (ls.drop g.borrow.length).map (·.2.id)

/-- Identities for the capabilities a callee gives, from the record at `k + 1`. -/
def callIds (k : Nat) (S : STy) : List Nat :=
  match f.tyAt (k + 1) with
  | some S' => (S'.caps.filter (fun (c : HCap) => !S.caps.any (fun d => d.id == c.id))).map (·.id)
  | none => []

/-- The type after the call returns, with the callee's outputs and proved memory effects. -/
def afterCall (S : STy) (g : Sig) (θ : Subst) (ls : List (BytesCap × HCap)) (ids : List Nat) : STy :=
  let x := f.freshAt S
  let ρ := θ ++ g.outVars.zipIdx.map fun (p : Var × Nat) => (p.1, IExpr.var (x + p.2))
  let base := S.caps.foldr (fun (c : HCap) m => max (c.id + 1) m) 0
  { S with
    -- preserved registers kept; the `out` ones typed by the callee; every other one a fresh
    -- word (after the renamed `out` variables)
    regs := S.regs.filter (fun p => preservedRegs.contains p.1) ++
      g.outRegs.map (fun p => (p.1, p.2.subst ρ)) ++
      ((List.finRange 32).filter fun r => !preservedRegs.contains r && !g.outRegs.any (·.1 == r)).map
        fun r => (r, IExpr.var (x + g.outVars.length + r.val))
    facts := g.post.subst ρ :: S.facts
    caps := (S.caps.filter (fun c => !(takenIds g ls).contains c.id)).map (afterBorrow S g ρ ls) ++
      g.give.zipIdx.map fun (p : Cap × Nat) =>
        { id := ids.getD p.2 (base + p.2), origin := none, cap := p.1.subst ρ } }

/-- The words from `f`'s entry that a callee's domain must avoid: `f`'s code, and for a
    callee that never returns also the word after it, where a last call returns to. -/
def callSpan (g : Sig) : Nat := if g.noReturn then f.size + 1 else f.size

/-- A call from point `k` of the callee at `t` (in the table), returning to `k + 1`. -/
def callAt (k : Nat) (S : STy) (t : Word) : Bool :=
  match f.callees.lookup t with
  | none => false
  | some g =>
    match callInst S g with
    | none => false
    | some θ =>
      (g.inRegs.all fun p => match S.reg p.1 with
        | some e => S.entEqMod e (p.2.subst θ)
        | none => false) &&
      S.ent (g.pre.subst θ) &&
      decide (S.depth + g.stack ≤ f.sig.stack) &&
      match lends S g θ with
      | none => false
      | some ls =>
        let S' := f.afterCall S g θ ls (f.callIds k S)
        lendsApart S ls && (ls.drop g.borrow.length).all (·.2.cap.exclusive) &&
        f.callHeldOk S g ls &&
        decide ((S'.caps.map (·.id)).Nodup) && (g.noReturn || f.edge (some k) S' (k + 1))

/-- `jal ra, off` to a callee in the table. -/
def callOk (k : Nat) (S : STy) (off : BitVec 21) : Bool := f.callAt k S (f.pcOf k + off.signExtend 64)

/-- Architecturally computed target of a register call. -/
def regCallTarget (base : Word) (off : BitVec 12) : Word :=
  (base + off.signExtend 64) &&& ~~~1

/-- The two possible source words for each aligned callee address. -/
def regCallBases (f : Fn) (off : BitVec 12) : List Word :=
  f.callees.flatMap fun (address, _) =>
    [address - off.signExtend 64, address + 1 - off.signExtend 64]

def regCallCases (e : IExpr) (xs : List Word) : Constr :=
  xs.foldr (fun base rest => .or (Constr.eqMod e (.lit base.toNat)) rest) (.le (.lit 1) (.lit 0))

/-- Check the constant fast path or a finite set of possible register calls. -/
def callRegOk (k : Nat) (S : STy) (rs : Reg) (off : BitVec 12) : Bool :=
  match S.reg rs with
  | some e =>
    if e.terms.isEmpty then f.callAt k S (regCallTarget (BitVec.ofInt 64 e.const) off)
    else S.ent (regCallCases e ((f.regCallBases off).filter fun base =>
      f.callAt k S (regCallTarget base off)))
  | none => false

/-- A tail call of the callee at `t` (`tail`, 健全性の証明 末尾呼出し): the call's check, at
    depth 0 with `ra` still the entry's, and the type after the callee returns passes this
    function's return check (without `ra`: the callee returned through it). -/
def tailAt (S : STy) (t : Word) : Bool :=
  match f.callees.lookup t with
  | none => false
  | some g =>
    match callInst S g with
    | none => false
    | some θ =>
      (g.inRegs.all fun p => match S.reg p.1 with
        | some e => S.entEqMod e (p.2.subst θ)
        | none => false) &&
      S.ent (g.pre.subst θ) &&
      decide (S.depth = 0) && decide (g.stack ≤ f.sig.stack) &&
      (match S.reg 1, f.regVar.lookup 1 with
        | some e, some x => S.entEqMod e (.var x)
        | _, _ => false) &&
      match lends S g θ with
      | none => false
      | some ls =>
        let S' := f.afterCall S g θ ls []
        lendsApart S ls && (ls.drop g.borrow.length).all (·.2.cap.exclusive) &&
        f.callHeldOk S g ls &&
        decide ((S'.caps.map (·.id)).Nodup) &&
        f.retOkOn preservedRegs S' (f.retWitness S')

/-- `jalr zero, off(rs)` with `rs` a known constant: clang's `tail f`. -/
def tailRegOk (S : STy) (rs : Reg) (off : BitVec 12) : Bool :=
  match S.reg rs with
  | some e => e.terms.isEmpty && f.tailAt S ((BitVec.ofInt 64 e.const + off.signExtend 64) &&& ~~~1)
  | none => false

/-- `auipc rd, imm`: the address is known, since the checked image fixes where point `k` is. -/
def auipcOk (k : Nat) (S : STy) (rd : Reg) (imm : BitVec 20) : Bool :=
  rd != 2 && f.edge (some k)
    (S.setReg rd (some (.lit ((f.pcOf k + (imm.setWidth 32 <<< 12).signExtend 64).toNat : Int)))) (k + 1)

/-- Check instruction `k`, decoded as `i`, at a point of type `S`. -/
def instrAt (k : Nat) (S : STy) : Instr → Bool
  | .branch op rs1 rs2 off => f.branchOk k S op rs1 rs2 off
  | .jal rd off => if rd == 1 then f.callOk k S off else rd == 0 && f.jalOk k S off
  | .jalr rd rs1 off =>
    if rd == 1 then f.callRegOk k S rs1 off
    else rd == 0 && ((rs1 == 1 && off == 0 && f.ret S) || f.tailRegOk S rs1 off)
  | .load op rd rs off => f.loadOk k S op rd rs off
  | .store op rs1 rs2 off => f.storeOk k S op rs1 rs2 off
  | .ecall => f.ecallOk k S
  | .unimp => false
  | .lui rd imm => f.arithOk k S (.lui rd imm)
  | .auipc rd imm => f.auipcOk k S rd imm
  | .iop op rd rs imm => if rd == 2 then f.frameOk k S op rs imm else f.arithOk k S (.iop op rd rs imm)
  | .addiw rd rs imm => f.arithOk k S (.addiw rd rs imm)
  | .shift op rd rs sh => f.arithOk k S (.shift op rd rs sh)
  | .shiftw op rd rs sh => f.arithOk k S (.shiftw op rd rs sh)
  | .rop op rd a b => f.arithOk k S (.rop op rd a b)
  | .rwop op rd a b => f.arithOk k S (.rwop op rd a b)
  | .uop op rd a => f.arithOk k S (.uop op rd a)

/-- Check instruction `k` of the image. -/
def instr (c : Code) (k : Nat) : Bool :=
  match f.tyAt k, c.instr (f.pcOf k) with
  | some S, some i => f.instrAt k S i
  | some _, none => false
  -- no type in the record: no edge reaches the point (every edge needs its target's type)
  | none, _ => true

/-- The frame fits the stack; its slots and ranges lie inside it and apart (S4). -/
def frameDeclOk : Bool :=
  match f.frame with
  | none => true
  | some F =>
    F.size % 16 == 0 && F.size ≤ f.sig.stack && F.slots.Nodup &&
    F.slots.all (fun j => j % 8 == 0 && j + 8 ≤ F.size) &&
    F.addr.all (fun r => r.1 + r.2 ≤ F.size) &&
    (F.slots.map (fun j => (j, 8)) ++ F.addr).zipIdx.all fun (r, i) =>
      (F.slots.map (fun j => (j, 8)) ++ F.addr).zipIdx.all fun (q, j) =>
        i == j || r.1 + r.2 ≤ q.1 || q.1 + q.2 ≤ r.1

/-- A signature mentions parameters on entry and parameters and `out` variables on exit. -/
def Sig.scoped (σ : Sig) : Bool :=
  (σ.inRegs.all fun p => p.2.vars.all σ.params.contains) &&
  (σ.pre.vars.all σ.params.contains) &&
  (σ.borrow.all fun b => b.cap.guard.vars.all σ.params.contains &&
    match b.cap.kind with
    | .bytes x => (x.base.vars ++ x.len.vars ++ x.fields.flatMap (·.ty.vars)).all σ.params.contains &&
        (b.outFields.flatMap (·.ty.vars)).all (fun y => σ.params.contains y || σ.outVars.contains y)
    | .token _ => true) &&
  (σ.outRegs.all fun p => p.2.vars.all (fun y => σ.params.contains y || σ.outVars.contains y)) &&
  (σ.post.vars.all (fun y => σ.params.contains y || σ.outVars.contains y)) &&
  σ.outVars.Nodup && (σ.outVars.all fun y => !σ.params.contains y)

/-- The call rule requires scoped signatures and caller-saved output registers.
    A callee giving back a heap region must hold the heap token. -/
def calleeOk (g : Sig) : Bool :=
  Sig.scoped g && g.params.Nodup &&
  (g.entryCaps.all fun c => c.guard == .tt) && g.tokNames.Nodup &&
  (g.inRegs.all fun p => p.1 != 1) &&
  (g.outRegs.all fun p => !preservedRegs.contains p.1) &&
  (g.take.all fun c => c.vars.all g.params.contains) &&
  (g.give.all fun c => (match c.kind with
      | .bytes x => (!x.heap || g.tokNames.contains heapTok)
      | .token _ => true) &&
    c.vars.all (fun y => g.params.contains y || g.outVars.contains y))

/-- The structural conditions: loops nested, variables apart. -/
def structOk : Bool :=
  let σ := f.sig
  σ.take.all (fun c => c.vars.all σ.params.contains) &&
  σ.give.all (fun c => c.exclusive &&
    c.vars.all (fun y => σ.params.contains y || σ.outVars.contains y)) &&
  (f.callees.all fun p => calleeOk p.2) &&
  f.frameDeclOk &&
  σ.borrow.all (fun b => b.cap.guard == .tt) &&
  (keptRegs.all fun r => (f.regVar.lookup r).isSome) &&
  (f.protectedVars.Nodup) &&
  ((List.range f.sig.entryCaps.length).map f.entryId).Nodup &&
  (f.protectedVars.all (· < f.fresh)) &&
  -- τ: none (address order) or a permutation of the points
  (f.tau.isEmpty || (f.tau.length == f.size && (List.range f.size).all f.tau.contains)) &&
  (f.loops.all fun L => f.pos L.head ≤ f.pos L.last && L.last < f.size &&
     L.vars.all (fun x => x < f.fresh && !f.protectedVars.contains x) &&
     L.meas.vars.all (· < f.fresh)) &&
  decide ((f.loops.map (f.pos ·.head)).Pairwise (· < ·)) &&
  decide (f.entry.toNat % 4 = 0) && decide (4 * f.size < 2 ^ 64) &&
  (f.loops.all fun K => f.loops.all fun L =>
    K.head == L.head || f.pos L.last < f.pos K.head || f.pos K.last < f.pos L.head ||
    (f.pos K.head < f.pos L.head && f.pos L.last ≤ f.pos K.last) ||
    (f.pos L.head < f.pos K.head && f.pos K.last ≤ f.pos L.last)) &&
  -- the signature mentions parameters on entry and parameters and `out` variables on exit
  (σ.inRegs.all fun p => p.2.vars.all σ.params.contains) &&
  (σ.pre.vars.all σ.params.contains) &&
  (σ.borrow.all fun b => b.cap.guard.vars.all σ.params.contains &&
    match b.cap.kind with
    | .bytes x => (x.base.vars ++ x.len.vars ++ x.fields.flatMap (·.ty.vars)).all σ.params.contains &&
        (b.outFields.flatMap (·.ty.vars)).all (fun y => σ.params.contains y || σ.outVars.contains y)
    | .token _ => true) &&
  (σ.outRegs.all fun p => p.2.vars.all (fun y => σ.params.contains y || σ.outVars.contains y)) &&
  (σ.post.vars.all (fun y => σ.params.contains y || σ.outVars.contains y)) &&
  (σ.outVars.all fun y => !f.protectedVars.contains y) && σ.outVars.Nodup &&
  -- a function that is not `partial` calls no `partial` function
  (σ.isPartial || f.callees.all fun p => !p.2.isPartial)

/-- The whole function. -/
def check (c : Code) : Bool :=
  f.structOk && f.edge none f.initTy 0 && (List.range f.size).all (f.instr c)

/-- `check` from its parts, each its own (smaller) kernel computation (docs/typed/checkers.md
    "Certificates"): the structure and the entry edge, and every point. -/
theorem check_of_parts {c : Code} (hs : (f.structOk && f.edge none f.initTy 0) = true)
    (hi : (List.range f.size).all (f.instr c) = true) : f.check c = true := by
  unfold check; simp only [Bool.and_eq_true] at hs ⊢; exact ⟨hs, hi⟩

/-- `check_of_parts` with the size given as a literal (`hn := rfl` unfolds only `size`), so
    assembling the per-point theorems never compares two `List.all` terms by evaluation. -/
theorem check_of_parts_n {c : Code} {n : Nat} (hn : f.size = n)
    (hs : (f.structOk && f.edge none f.initTy 0) = true)
    (hi : (List.range n).all (f.instr c) = true) : f.check c = true :=
  f.check_of_parts hs (hn ▸ hi)

end Fn

theorem rangeAll_zero (p : Nat → Bool) : (List.range 0).all p = true := rfl

theorem rangeAll_succ {p : Nat → Bool} {n : Nat} (h : (List.range n).all p = true)
    (hn : p n = true) : (List.range (n + 1)).all p = true := by
  rw [List.range_succ, List.all_append]; simp [h, hn]

theorem rangeAll_single {p : Nat → Bool} {k : Nat} (h : p k = true) :
    (List.range' k 1).all p = true := by simpa using h

/-- Join two independently checked consecutive chunks without re-evaluating any check. -/
theorem rangeAll_join {p : Nat → Bool} {start m n : Nat}
    (left : (List.range' start m).all p = true)
    (right : (List.range' (start + m) n).all p = true) :
    (List.range' start (m + n)).all p = true := by
  rw [← List.range'_append_1, List.all_append, left, right, Bool.true_and]

end NoCompiler.Typed
