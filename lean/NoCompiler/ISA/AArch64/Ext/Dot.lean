import Arm64.Trusted.ISA.State

/-
Dot product, FEAT_DotProd (Armv8.2-A, Cortex-A55/A76 and later): `SDOT`/`UDOT`, the vector
form (`Vd.2s/4s += Vn.8b/16b · Vm.8b/16b`) and the by-element form (`… · Vm.4b[i]`).
Part of nocompiler's extension layer (docs/implementation/isa.md): instructions upstream's
vendored ISA does not have, written here in upstream's terms (`Arm64.State`, its vector register
file) and nowhere else. Part of the trusted base of an AArch64 result.

Encodings (Arm ARM, "Advanced SIMD three same (extra)" and "vector x indexed element"), with
size = 10 the only allocated size:

    vector       0 Q U 01110 10 0 Rm   1001 0 1 Rn Rd     U = 0 SDOT, 1 UDOT
    by element   0 Q U 01111 10 L M Rm 1110 H 0 Rn Rd     index = H:L, m = M:Rm (v0..v31)

Pseudocode (`SDOT`/`UDOT`, both forms): for each 32-bit lane `e` of the result (2 for Q = 0, 4
for Q = 1), `Vd.S[e] := Vd.S[e] + Σ_{k<4} ext(Vn.B[4e+k]) · ext(Vm.B[j(e)+k])` modulo 2^32, with
`ext` signed for SDOT and unsigned for UDOT, `j(e) = 4e` for the vector form and `4·index` for
the by-element form. `V[d] = result` writes `datasize` bits, so for Q = 0 the upper 64 bits of
`Vd` become zero.
-/
namespace NoCompiler.A64.Ext.Dot
open Arm64

/-- `SDOT`/`UDOT`. `index = none`: the vector form; `some i`: the by-element form, `Vm.4b[i]`. -/
structure Instr where
  /-- `UDOT` (unsigned bytes) rather than `SDOT`. -/
  unsigned : Bool
  /-- 128-bit (`.4s ← .16b`) rather than 64-bit (`.2s ← .8b`). -/
  q : Bool
  rd : BitVec 5
  rn : BitVec 5
  rm : BitVec 5
  index : Option (Fin 4)
  deriving DecidableEq, Repr

/-- The two encodings above; `none` for every other word. -/
def decode (w : BitVec 32) : Option Instr :=
  let q := w.getLsbD 30
  let u := w.getLsbD 29
  let rd := w.extractLsb' 0 5
  let rn := w.extractLsb' 5 5
  let rm := w.extractLsb' 16 5
  if w &&& 0x9FE0FC00#32 == 0x0E809400#32 then
    some { unsigned := u, q, rd, rn, rm, index := none }
  else if w &&& 0x9FC0F400#32 == 0x0F80E000#32 then
    let h : Nat := if w.getLsbD 11 then 1 else 0
    let l : Nat := if w.getLsbD 21 then 1 else 0
    some { unsigned := u, q, rd, rn, rm, index := some ⟨(2 * h + l) % 4, Nat.mod_lt _ (by decide)⟩ }
  else none

/-- Byte `j` (0 to 15) of a vector register. -/
def byte (v : BitVec 128) (j : Nat) : BitVec 8 := v.extractLsb' (8 * j) 8

/-- A byte as an integer: unsigned for `UDOT`, signed for `SDOT`. -/
def int8 (unsigned : Bool) (b : BitVec 8) : Int := if unsigned then b.toNat else b.toInt

/-- Result lane `e`: the old lane plus the sum of four products, modulo 2^32. -/
def lane (i : Instr) (n m d : BitVec 128) (e : Nat) : BitVec 32 :=
  let j := match i.index with
    | none => 4 * e
    | some x => 4 * x.val
  let p (k : Nat) : Int := int8 i.unsigned (byte n (4 * e + k)) * int8 i.unsigned (byte m (j + k))
  d.extractLsb' (32 * e) 32 + BitVec.ofInt 32 (p 0 + p 1 + p 2 + p 3)

/-- The new value of `Vd`: four lanes, or two and the upper half zero. -/
def result (i : Instr) (n m d : BitVec 128) : BitVec 128 :=
  if i.q then lane i n m d 3 ++ lane i n m d 2 ++ lane i n m d 1 ++ lane i n m d 0
  else 0#64 ++ lane i n m d 1 ++ lane i n m d 0

/-- Execute: write `Vd`, advance the pc. Nothing else changes (no flags, no FPSR, no memory). -/
def exec (i : Instr) (s : State) : State :=
  (s.writeVReg128 i.rd (result i (s.readVReg128 i.rn) (s.readVReg128 i.rm) (s.readVReg128 i.rd))).advancePC

end NoCompiler.A64.Ext.Dot
