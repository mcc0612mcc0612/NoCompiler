import NoCompiler.ISA.AArch64.Ext.Dot

/-
nocompiler's AArch64 extension layer (docs/implementation/isa.md): the instructions it adds to
upstream's vendored ISA, one constructor per family, each family in its own file with its
syntax, decoder and execution. Today: dot product (`Ext/Dot.lean`). A later family (SVE, …)
adds a constructor here, a line in `decode` and a line in `exec`, and nothing else in this layer.

`A64/Machine.lean` tries `decode` only on words upstream's `Arm64.decode` leaves undecoded, so
an extension can only give a meaning to a word that had none. Part of the trusted base of an
AArch64 result.
-/
namespace NoCompiler.A64.Ext

/-- An instruction of the extension layer. -/
inductive Instr where
  | dot (i : Dot.Instr)
  deriving DecidableEq, Repr

/-- The extension's decoder: the families in turn. Families decode disjoint encodings. -/
def decode (w : BitVec 32) : Option Instr :=
  (Dot.decode w).map .dot

/-- Execute an extension instruction. -/
def exec : Instr → Arm64.State → Arm64.State
  | .dot i, s => Dot.exec i s

end NoCompiler.A64.Ext
