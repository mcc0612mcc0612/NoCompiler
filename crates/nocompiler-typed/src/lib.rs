//! Typed RISC-V and AArch64 assembly, v0: the checker for safe functions.
//!
//! Without `--prove`, "safe" means "accepted by this crate": the checker is trusted.

pub mod a64;
pub mod asm;
pub use nocompiler_proof::audit;
mod certgen;
mod certificate;
pub mod cfg;
pub mod check;
pub mod cli;
pub mod diagnostic;
pub mod export;
pub mod formula;
pub mod indirect;
pub mod isa;
pub use nocompiler_proof::lean_runtime;
pub mod ledger;
pub mod lin;
pub mod link;
pub mod object;
pub mod point;
pub mod presburger;
mod program;
pub mod prove;
mod release;
pub mod safe_prove;
pub mod sig;
pub mod syntax;
pub mod target;
pub mod thumb;
pub mod toolchain;
mod transfer;
