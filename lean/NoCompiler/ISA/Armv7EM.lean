import NoCompiler.ISA.Armv7EM.Isa
import NoCompiler.ISA.Armv7EM.Adequacy
import NoCompiler.ISA.Armv7EM.BranchTransfer
import NoCompiler.ISA.Armv7EM.CallProof
import NoCompiler.ISA.Armv7EM.ImageStep
import NoCompiler.ISA.Armv7EM.Lower
import NoCompiler.ISA.Armv7EM.Lower.Base
import NoCompiler.ISA.Armv7EM.Lower.Block
import NoCompiler.ISA.Armv7EM.Lower.Control
import NoCompiler.ISA.Armv7EM.Lower.Data
import NoCompiler.ISA.Armv7EM.Lower.Fields
import NoCompiler.ISA.Armv7EM.Lower.LoadBlock
import NoCompiler.ISA.Armv7EM.Lower.Memory
import NoCompiler.ISA.Armv7EM.Lower.Move
import NoCompiler.ISA.Armv7EM.Lower.RegisterShift
import NoCompiler.ISA.Armv7EM.Lower.Shift
import NoCompiler.ISA.Armv7EM.Machine
import NoCompiler.ISA.Armv7EM.Rel.Exec
import NoCompiler.ISA.Armv7EM.Rel.Infer
import NoCompiler.ISA.Armv7EM.Rel.Main
import NoCompiler.ISA.Armv7EM.Rel.Sound
import NoCompiler.ISA.Armv7EM.Rel.SoundBase
import NoCompiler.ISA.Armv7EM.Rel.Spec
import NoCompiler.ISA.Armv7EM.Spec
import NoCompiler.ISA.Armv7EM.Typed.Checker
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness.Core
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness.Point
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness.Step
import NoCompiler.ISA.Armv7EM.Typed.Checker.Soundness.Transfer
import NoCompiler.ISA.Armv7EM.Typed.Sem
import NoCompiler.ISA.Armv7EM.Typed.Api

/-!
`NoCompiler.ISA.Armv7EM`: ARMv7E-M (Thumb-2): the trusted model (`NoCompiler/ISA/Armv7EM/Isa.lean`), machine, lowering, the typed
checker with its soundness, and the relational checker.
Entry module: imports every `NoCompiler/ISA/Armv7EM/` module.
-/
