import NoCompiler.Typed.Checker.Base
import NoCompiler.ISA.RV64.Lower
import NoCompiler.Shared.MOpFrame
import NoCompiler.Generic.Transfer
import NoCompiler.Generic.Affine

/-!
Control transfers and affine register writes of the RV64 typed checker through the shared
lowering (M6d): branches, `jal zero`, the affine register writes (`lui`, `auipc`, `addi`,
`add`, `sub`, `slli`, `shNadd`), the register writes the lowering leaves opaque (by `Fn.arith`),
loads (into `x0` too, whose lowering loads into the lowering's temporary) and stores are checked by interpreting their lowered micro-operations
(`NoCompiler/RV64/Lower.lean`) with `Generic.Transfer`, on an abstract state of the type at the
point and the concrete program counter. The soundness of the step (execution, access
permissions, the successor's pc) comes from the lowering's correspondence
(`Generic.Transfer.checkInstruction_sound`); only the abstract domain's own transfers are proved
here (`Typed/Sound/CtlFlow.lean`).
-/
namespace NoCompiler.Typed

/-- A branch direction no run takes: the type before the branch refutes one of the
    direction's facts. Its edge needs no check (the target's type may mention values
    that exist only on the other paths into it). -/
def Fn.deadDir (S : STy) (ps : List Constr) : Bool := ps.any fun p => S.ent (.not p)

end NoCompiler.Typed

namespace NoCompiler.Typed.CtlFlow

open NoCompiler.Shared

abbrev LReg := RV64.Lower.Reg

/-- The abstract state: the type and the known program counter. -/
structure Q where
  S : STy
  pc : Word

/-- A branch condition as the lowering states it: the RV64 comparison and its registers. -/
def brOf : CExp 64 LReg → Option (BrOp × Reg × Reg)
  | .eq (.reg (some a)) (.reg (some b)) => some (.beq, a, b)
  | .not (.eq (.reg (some a)) (.reg (some b))) => some (.bne, a, b)
  | .slt (.reg (some a)) (.reg (some b)) => some (.blt, a, b)
  | .not (.slt (.reg (some a)) (.reg (some b))) => some (.bge, a, b)
  | .ult (.reg (some a)) (.reg (some b)) => some (.bltu, a, b)
  | .not (.ult (.reg (some a)) (.reg (some b))) => some (.bgeu, a, b)
  | _ => none

def known (q : Q) (c : CExp 64 LReg) : Option Bool :=
  Generic.Known.cond (fun _ => none) q.pc (fun _ => none) c

/-- The type's integer expression of a lowering register (none for the temporary). -/
def regIE (S : STy) : LReg → Option IExpr
  | some r => S.reg r
  | none => none

/-- The integer expression of an operand: `Generic.Affine` (add, sub, shifts by a constant,
    literals as signed integers, the known pc). -/
def affine (q : Q) (e : VExp 64 LReg) : Option IExpr :=
  Generic.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) e

/-- The checker's own rules the transfers use (defined in Check.lean, after this file). -/
structure Rules where
  facts : STy → BrOp → IExpr → IExpr → List Constr × List Constr
  load : STy → LdOp → Reg → IExpr → Option STy
  store : STy → Nat → Option IExpr → IExpr → Option STy
  /-- The instruction-level arithmetic rules (`Fn.arith`), for the operations the lowering
      leaves opaque (`Machine.lean`'s evaluation). -/
  arith : STy → Instr → Option STy
  /-- The frame slot of an access `off(rs)` (`Fn.slotAt`). -/
  slot : STy → Reg → BitVec 12 → Option Nat
  /-- `addi sp, sp, imm`: the prologue or the epilogue (`Fn.frameStep`). -/
  frame : STy → BitVec 12 → Option STy

/-- The RV64 load a lowered access stands for. -/
def ldOf (acc : Access) : Option LdOp :=
  [LdOp.lb, .lh, .lw, .ld, .lbu, .lhu, .lwu].find? fun op =>
    acc == RV64.Lower.acc op.width (RV64.Lower.ldSigned op)

/-- The RV64 instruction an opaque register write of the lowering performs (`Lower.writeOp`). -/
def instrOf (x : RV64.Lower.Opaque) (rd : Reg) : List LReg → Option Instr
  | [some a, some b] =>
    match x with
    | .r op => some (.rop op rd a b)
    | .rw op => some (.rwop op rd a b)
    | _ => none
  | [some a] =>
    match x with
    | .u op => some (.uop op rd a)
    | .i op imm => if (imm.setWidth 12).signExtend 64 = imm then some (.iop op rd a (imm.setWidth 12)) else none
    | .sh op n => if n < 64 then some (.shift op rd a (BitVec.ofNat 6 n)) else none
    | .shw op n => if n < 32 then some (.shiftw op rd a (BitVec.ofNat 5 n)) else none
    | .addiw imm => if (imm.setWidth 12).signExtend 64 = imm then some (.addiw rd a (imm.setWidth 12)) else none
    | _ => none
  | _ => none

/-- Structural equality of lowered expressions (`VExp`'s derived equality). -/
def vbeq (a b : VExp 64 LReg) : Bool := a == b

/-- The registers of an expression, in order. -/
def regsOf : VExp 64 LReg → List Reg
  | .reg (some r) => [r]
  | .bin _ a b => regsOf a ++ regsOf b
  | .not a => regsOf a
  | _ => []

/-- The literals of an expression, in order. -/
def litsOf : VExp 64 LReg → List Word
  | .lit c => [c]
  | .bin _ a b => litsOf a ++ litsOf b
  | .not a => litsOf a
  | _ => []

def ropsDirect : List ROp :=
  [.add, .sub, .sll, .srl, .sra, .xor, .or, .and, .mul, .sh1add, .sh2add, .sh3add, .andn, .orn, .xnor]
def iopsDirect : List IOp := [.addi, .xori, .ori, .andi]
def shopsDirect : List ShOp := [.slli, .srli, .srai]

/-- The RV64 instruction a register write `rd := e` of the lowering performs, when `e` is the
    expression of a register operation (`Lower.rExp`, `iExp`, `shExp`). -/
def instrOfExp (rd : Reg) (e : VExp 64 LReg) : Option Instr :=
  match regsOf e with
  | [a, b] =>
    (ropsDirect.find? fun op => (RV64.Lower.rExp op (RV64.Lower.readReg a) (RV64.Lower.readReg b)).any (vbeq · e)).map
      fun op => .rop op rd a b
  | [a] =>
    match litsOf e with
    | [c] =>
      match iopsDirect.find? (fun op =>
          (RV64.Lower.iExp op (RV64.Lower.readReg a) (RV64.Lower.imm64 (c.setWidth 12))).any (vbeq · e)) with
      | some op => some (.iop op rd a (c.setWidth 12))
      | none =>
        (shopsDirect.find? fun op => (RV64.Lower.shExp op (RV64.Lower.readReg a) (c.setWidth 6)).any (vbeq · e)).map
          fun op => .shift op rd a (c.setWidth 6)
    | _ => none
  | _ => none

/-- The register and offset of an RV64 address (`Lower.eaExp`). -/
def addrOf : VExp 64 LReg → Option (Reg × BitVec 12)
  | .bin .add (.reg (some rs)) (.lit c) =>
    if (c.setWidth 12).signExtend 64 = c then some (rs, c.setWidth 12) else none
  | _ => none

/-- The frame slot an address names, for an access of the given kind. -/
def slotOf (R : Rules) (S : STy) (a : VExp 64 LReg) : Option Nat :=
  (addrOf a).bind fun p => R.slot S p.1 p.2

/-- The immediate of `addi sp, sp, imm`. -/
def frameImm : Option Instr → Option (BitVec 12)
  | some (.iop .addi rd rs imm) => if rd = 2 ∧ rs = 2 then some imm else none
  | _ => none

/-- The type after storing a register of expression `v` to frame slot `j`. -/
def slotPut (S : STy) (j : Nat) (v : Option IExpr) : STy :=
  { S with slots := (match v with
    | some e => [(j, e)]
    | none => []) ++ S.slots.filter (·.1 != j) }

/-- `e` reads the lowering's temporary. -/
def vTmp (e : VExp 64 LReg) : Bool := e.mentions none

/-- `c` reads the lowering's temporary. -/
def cTmp (c : CExp 64 LReg) : Bool := c.mentions none

/-- A micro-operation the domain cannot run without knowing the temporary: it reads it, writes
    it by an opaque operation, or is not one the domain runs. -/
def readsTmp : RV64.Lower.Op → Bool
  | .setReg _ e => vTmp e
  | .load _ _ a => vTmp a
  | .store _ a v => vTmp a || vTmp v
  | .guard c => cTmp c
  | .setPc e => vTmp e
  | .opaque _ ds srcs => ds.contains none || srcs.contains none
  | _ => true

def step0 (f : Fn) (R : Rules) (q : Q) : RV64.Lower.Op → Option Q
  | .guard c => if known q c = some true then some q else none
  | .setPc e => (Generic.Known.eval (fun _ => none) q.pc (fun _ => none) e).map fun pc => { q with pc }
  -- a register write: its affine expression, else a fresh word (`sp` and `x0` are not written
  -- here: the frame rules own `sp`, and a lowering never writes `x0`)
  -- `sp`: only `addi sp, sp, imm`, by the frame rules
  | .setReg (some rd) e =>
    if rd = 0 then none else
    if rd = 2 then
      match frameImm (instrOfExp 2 e) with
      | some imm => (R.frame q.S imm).map fun S => { q with S }
      | none => none
    else
    match affine q e with
    | some ie => some { q with S := q.S.setReg rd (some ie) }
    | none =>
      -- a register operation the lowering states directly: the instruction's arithmetic rule
      match instrOfExp rd e with
      | some i => (R.arith q.S i).map fun S => { q with S }
      | none => some { q with S := Fn.anyWord q.S rd (f.freshAt q.S) }
  -- the lowering's temporary is not tracked: a write to it changes nothing the type states
  | .setReg none _ => some q
  -- a load into `x0` (the lowering loads into the temporary): checked as an access, by the
  -- frame slot or `Fn.loadE` rule with destination `x0` (whose type is unchanged)
  | .load none acc a =>
    match ldOf acc with
    | none => none
    | some op =>
      match (if op = .ld then slotOf R q.S a else none) with
      | some _ => some q
      | none =>
        match affine q a with
        | some a0 => (R.load q.S op 0 a0).map fun S => { q with S }
        | none => none
  -- a load into a register other than `x0`/`sp`, at an affine address (`Fn.loadE`)
  | .load (some rd) acc a =>
    if rd = 0 ∨ rd = 2 then none else
    match ldOf acc with
    | none => none
    | some op =>
      -- a doubleword frame slot, else `Fn.loadE` at the affine address
      match (if op = .ld then slotOf R q.S a else none) with
      | some j => some { q with S := q.S.setReg rd (q.S.slots.lookup j) }
      | none =>
        match affine q a with
        | some a0 => (R.load q.S op rd a0).map fun S => { q with S }
        | none => none
  -- a store of a register at an affine address (`Fn.storeE`)
  | .store acc a (.reg (some r)) =>
    -- a doubleword frame slot, else `Fn.storeE` at the affine address
    match (if acc = RV64.Lower.acc 8 false then slotOf R q.S a else none) with
    | some j => some { q with S := slotPut q.S j (q.S.reg r) }
    | none =>
    match affine q a with
    | some a0 =>
      if acc = RV64.Lower.acc acc.bytes false ∧ 0 < acc.bytes then
        (R.store q.S acc.bytes (q.S.reg r) a0).map fun S => { q with S }
      else none
    | none => none
  -- an opaque register write: the instruction's own arithmetic rule
  | .opaque x [some rd] srcs =>
    if rd = 0 ∨ rd = 2 then none else
    match instrOf x rd srcs with
    | some i => (R.arith q.S i).map fun S => { q with S }
    | none => none
  | _ => none

/-- A step of the domain: none for an operation that reads the temporary (its value is not
    tracked). -/
def step (f : Fn) (R : Rules) (q : Q) (op : RV64.Lower.Op) : Option Q :=
  if readsTmp op then none else step0 f R q op

/-- On a branch edge: the facts of the comparison's outcome (`Fn.branchFacts`); none for a
    direction the type refutes. -/
def assume (facts : STy → BrOp → IExpr → IExpr → List Constr × List Constr) (q : Q)
    (c : CExp 64 LReg) (b : Bool) : Option Q :=
  match brOf c with
  | some (op, r1, r2) =>
    match q.S.reg r1, q.S.reg r2 with
    | some e1, some e2 =>
      let ps := if b then (facts q.S op e1 e2).1 else (facts q.S op e1 e2).2
      -- a dead direction (`Fn.deadDir`) is pruned: no run takes it
      if Fn.deadDir q.S ps then none else some { q with S := q.S.addFacts ps }
    | _, _ => some q
  | none => some q

def transfer (f : Fn) (R : Rules) : Generic.Transfer 64 LReg RV64.Lower.Opaque Q where
  step := step f R
  assume := assume R.facts

/-- The index of a program counter inside the function, if it is one. -/
def Fn.indexOf (f : Fn) (pc : Word) : Nat := (pc - f.entry).toNat / 4

/-- Every lowered path ends at an instruction of the function, by an edge the checker accepts. -/
def Fn.flowOk (f : Fn) (R : Rules) (k : Nat) (S : STy) (i : Instr) : Bool :=
  RV64.Lower.isa.checkTransfer i fun ops =>
    (transfer f R).check ops ⟨S, f.pcOf k⟩ fun q =>
      f.pcOf (Fn.indexOf f q.pc) == q.pc && f.edge (some k) q.S (Fn.indexOf f q.pc)

end NoCompiler.Typed.CtlFlow
