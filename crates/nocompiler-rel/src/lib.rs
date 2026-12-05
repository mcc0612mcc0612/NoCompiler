//! nocompiler-rel: relational (equivalence) checking of RISC-V functions.
//!
//! The command line is `cli::run` (the `nocompiler-rel` binary, and `nocompiler equiv`).

pub mod a64;
mod a64_infer;
pub mod check;
pub mod cli;
pub mod emu;
pub mod infer;
pub mod kernel;
pub mod linalg;
mod linked_region;
pub mod prove;
mod release;
pub mod relcert;
pub mod rules;
pub mod sigpre;
pub mod smt;
