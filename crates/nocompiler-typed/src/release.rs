//! The release of `nocompiler safe prove`: one Lean module per typed-assembly file with, for
//! every function that has a signature and an address in the linked image,
//!
//! ```text
//! def stmt_<f> (T : TokEnv) : Prop := Meets code dom_<f> <entry> T sig_<f>     -- the statement
//! theorem safe_<f> (T : TokEnv) (h_<g> : stmt_<g> T) … : stmt_<f> T            -- when proved
//! ```
//!
//! `stmt_<f>` is always there (`MeetsP` for a `partial` signature). `safe_<f>` is there when
//! the kernel proved `chk_<f>` and the soundness step in the same Lean job: `Prog.check_sound`
//! on `[fn_<f>]` with `f`'s direct callees as the external functions, so its hypotheses are
//! exactly their statements. A function the Rust checker refuted, one the kernel did not prove,
//! and an assumed contract have the statement only. A statement without a theorem is not a
//! claim that the function is unsafe.
//!
//! The domain of a function with a checker record is its code and its callees' domains
//! (`Fn.domIn`); of any other function, its own code range.

use crate::asm::{self, Program};
use crate::export::callees_in;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// The import the soundness step needs; the checker's record imports the checker alone.
pub(crate) const IMPORT: &str = "import NoCompiler.Typed.Checker.Soundness.Prog\n";

const AXIOM_REPORT: &str = "NOCOMPILER_RELEASE_AXIOMS ";

struct Entry {
    id: String,
    partial: bool,
    /// Direct callees, for a function with a checker record (`fn_<id>`); `None` otherwise.
    callees: Option<Vec<String>>,
    /// What the Rust checker says about the function.
    status: String,
    /// The Rust checker rejected the function.
    refuted: bool,
    /// The `def stmt_<id>` line.
    stmt: String,
}

/// The statements of one file.
pub(crate) struct Plan {
    /// `dom_`, `ext_` and `stmt_` definitions, each after the ones it uses.
    pub prelude: String,
    entries: BTreeMap<String, Entry>,
    /// The functions in the order of the prelude.
    order: Vec<String>,
}

/// How one function was released.
pub(crate) enum Outcome {
    Theorem,
    Statement(String),
}

fn first_line(s: &str) -> &str {
    s.lines().next().unwrap_or("")
}

/// Text inside a Lean comment.
fn in_comment(s: &str) -> String {
    s.replace("-/", "- /").replace("/-", "/ -")
}

/// What the ledger of `safe check` says about a function without a record.
fn status_of(f: &Value, has_body: bool) -> String {
    match f["status"].as_str().unwrap_or("") {
        "rejected" => {
            let e = &f["error"];
            let msg = e["message"].as_str().unwrap_or("");
            let goal = msg
                .lines()
                .map(str::trim)
                .find(|l| l.starts_with("failed goal:"))
                .map(|g| format!("; {g}"))
                .unwrap_or_default();
            format!(
                "refuted by the checker at line {} [{}]: {}{goal}",
                e["line"],
                e["rule"].as_str().unwrap_or(""),
                first_line(msg)
            )
        }
        "assumed" => "assumed contract (unsafe: the body is not checked)".into(),
        "external" | "declared" if !has_body => {
            "assumed contract (no body in this file: linked as a `ret` stub)".into()
        }
        "external" => "assumed contract (extern: the body is not checked)".into(),
        other => format!("no checker record (checker status: {other})"),
    }
}

impl Plan {
    /// `text`: the typed assembly. `ledger`: `safe check --ledger` on it. `symbols`: name →
    /// (address, size) in the linked image. `records`: the functions with an `fn_` record.
    pub(crate) fn new(
        text: &str,
        ledger: &Value,
        symbols: &BTreeMap<String, (u64, u64)>,
        records: &[String],
        ident: fn(&str) -> String,
    ) -> Result<Plan, String> {
        let prog: Program = asm::parse(text).map_err(|e| format!("line {}: {}", e.line, e.msg))?;
        let partial: BTreeMap<&str, bool> = prog
            .sigs
            .iter()
            .map(|(s, _)| (s.name.as_str(), s.partial))
            .collect();
        let ledger_fns: BTreeMap<&str, &Value> = ledger["functions"]
            .as_array()
            .ok_or("the checker's ledger lists no functions")?
            .iter()
            .filter_map(|f| Some((f["name"].as_str()?, f)))
            .collect();
        let mut plan = Plan {
            prelude: String::new(),
            entries: BTreeMap::new(),
            order: vec![],
        };
        // functions without a record: the address and the code range are literals
        for (name, is_partial) in &partial {
            if records.iter().any(|r| r == name) {
                continue;
            }
            let Some(&(addr, sym_size)) = symbols.get(*name) else {
                continue;
            };
            let body = prog.funcs.iter().find(|f| f.name == *name);
            let words: usize = body.map_or(0, |f| f.instrs.iter().map(|i| i.instr.words()).sum());
            let size = if words > 0 {
                4 * words as u64
            } else {
                sym_size.max(4)
            };
            let status = match ledger_fns.get(name) {
                Some(f) => status_of(f, words > 0),
                None => "no checker verdict".into(),
            };
            let id = ident(name);
            let meets = if *is_partial { "MeetsP" } else { "Meets" };
            let stmt = format!(
                "def stmt_{id} (T : TokEnv) : Prop := {meets} code dom_{id} 0x{addr:x}#64 T sig_{id}"
            );
            let _ = write!(
                plan.prelude,
                "def dom_{id} : Dom := [(0x{addr:x}#64, {size})]\n/-- `{name}`: {} -/\n{stmt}\n\n",
                in_comment(&status)
            );
            let refuted = ledger_fns
                .get(name)
                .is_some_and(|f| f["status"] == "rejected");
            plan.order.push(name.to_string());
            plan.entries.insert(
                name.to_string(),
                Entry {
                    id,
                    partial: *is_partial,
                    callees: None,
                    status,
                    refuted,
                    stmt,
                },
            );
        }
        // functions with a record, callee-first
        let mut visiting = BTreeSet::new();
        for name in records {
            plan.record(
                name,
                &prog,
                &partial,
                symbols,
                records,
                ident,
                &mut visiting,
            )?;
        }
        Ok(plan)
    }

    #[allow(clippy::too_many_arguments)]
    fn record(
        &mut self,
        name: &str,
        prog: &Program,
        partial: &BTreeMap<&str, bool>,
        symbols: &BTreeMap<String, (u64, u64)>,
        records: &[String],
        ident: fn(&str) -> String,
        visiting: &mut BTreeSet<String>,
    ) -> Result<(), String> {
        if self.entries.contains_key(name) {
            return Ok(());
        }
        if !visiting.insert(name.to_string()) {
            return Err(format!("{name} is in a call cycle"));
        }
        let callees = callees_in(prog, name);
        let mut ext = vec![];
        for g in &callees {
            if records.contains(g) {
                self.record(g, prog, partial, symbols, records, ident, visiting)?;
            }
            let (Some(e), Some(&(addr, _))) = (self.entries.get(g), symbols.get(g)) else {
                return Err(format!(
                    "{name} calls {g}, which has no signature or no address in the linked image"
                ));
            };
            ext.push(format!("(0x{addr:x}#64, sig_{0}, dom_{0})", e.id));
        }
        let id = ident(name);
        let is_partial = *partial
            .get(name)
            .ok_or_else(|| format!("{name} has a record but no signature"))?;
        let meets = if is_partial { "MeetsP" } else { "Meets" };
        let stmt = format!(
            "def stmt_{id} (T : TokEnv) : Prop := {meets} code dom_{id} fn_{id}.entry T sig_{id}"
        );
        let _ = write!(
            self.prelude,
            "def ext_{id} : Env := [{}]\n\
             def dom_{id} : Dom := fn_{id}.domIn ext_{id}\n\
             /-- `{name}`: accepted by the checker -/\n{stmt}\n\n",
            ext.join(", ")
        );
        self.order.push(name.to_string());
        self.entries.insert(
            name.to_string(),
            Entry {
                id,
                partial: is_partial,
                callees: Some(callees),
                status: "accepted by the checker".into(),
                refuted: false,
                stmt,
            },
        );
        Ok(())
    }

    /// The functions the Rust checker rejected, in the order of the prelude.
    pub(crate) fn refuted(&self) -> Vec<String> {
        self.order
            .iter()
            .filter(|n| self.entries[*n].refuted)
            .cloned()
            .collect()
    }

    /// What the Rust checker says about a function without a record.
    pub(crate) fn status(&self, name: &str) -> &str {
        &self.entries[name].status
    }

    /// The statements `safe_<name>` assumes: its direct callees'.
    pub(crate) fn assumes(&self, name: &str) -> Vec<String> {
        self.entries
            .get(name)
            .and_then(|e| e.callees.as_ref())
            .map(|cs| {
                cs.iter()
                    .map(|g| format!("stmt_{}", self.entries[g].id))
                    .collect()
            })
            .unwrap_or_default()
    }

    /// `theorem safe_<name>`, given `chk_<name>`; `Err` says why there is none to state.
    pub(crate) fn theorem(&self, name: &str) -> Result<String, String> {
        let e = self
            .entries
            .get(name)
            .ok_or_else(|| format!("{name} has no statement"))?;
        let callees = e
            .callees
            .as_ref()
            .ok_or_else(|| format!("{name} has no checker record"))?;
        let id = &e.id;
        if e.partial {
            if !callees.is_empty() {
                return Err(format!(
                    "partial function with calls ({}): the soundness theorem covers partial leaves only",
                    callees.join(", ")
                ));
            }
            return Ok(format!(
                "theorem safe_{id} (T : TokEnv) : stmt_{id} T :=\n  Fn.check_soundP_leaf fn_{id} code T chk_{id}\n"
            ));
        }
        if let Some(g) = callees.iter().find(|g| self.entries[*g].partial) {
            return Err(format!(
                "calls the partial function {g}: the soundness theorem needs total callees"
            ));
        }
        let ids: Vec<&str> = callees
            .iter()
            .map(|g| self.entries[g].id.as_str())
            .collect();
        let hyps: String = ids
            .iter()
            .map(|g| format!(" (h_{g} : stmt_{g} T)"))
            .collect();
        let mut t = format!(
            "set_option maxRecDepth 100000 in\n\
             theorem safe_{id} (T : TokEnv){hyps} : stmt_{id} T := by\n  \
             have hE : ∀ e ∈ ext_{id}, Meets code e.2.2 e.1 T e.2.1 := by\n    \
             intro e he\n"
        );
        if ids.is_empty() {
            let _ = writeln!(t, "    simp only [ext_{id}, List.not_mem_nil] at he");
        } else {
            let _ = writeln!(
                t,
                "    simp only [ext_{id}, List.mem_cons, List.not_mem_nil, or_false] at he\n    \
                 rcases he with {}",
                vec!["rfl"; ids.len()].join(" | ")
            );
            for g in &ids {
                let _ = writeln!(t, "    · exact h_{g}");
            }
        }
        let _ = write!(
            t,
            "  have hc : Prog.check code ext_{id} [fn_{id}] = true := by\n    \
             simp only [Prog.check, Generic.Typed.checkProgram, chk_{id}, Bool.true_and]\n    \
             decide +kernel\n  \
             exact Prog.check_sound [fn_{id}] ext_{id} hE hc\n    \
             (fn_{id}.entry, fn_{id}.sig, fn_{id}.domIn ext_{id}) (by simp [Prog.env])\n"
        );
        Ok(t)
    }

    /// The module of a file: the record and the linked code (`head`), the statements, and for
    /// each `Outcome::Theorem` its `chk_` theorem (`check`: its text, as the proof job stated
    /// it) and its `safe_` theorem. Returns the path and one summary line per function.
    pub(crate) fn write(
        &self,
        dir: &Path,
        stem: &str,
        head: &str,
        outcomes: &BTreeMap<String, Outcome>,
        check: impl Fn(&str) -> String,
    ) -> Result<(PathBuf, Vec<String>), String> {
        let mut o = format!(
            "{head}/-! ## Release (`nocompiler safe prove`)\n\n\
             `stmt_f` is the statement that `f` meets its signature. `safe_f` proves it from the\n\
             statements of `f`'s direct callees; each was checked by the Lean kernel in its own job,\n\
             this file as a whole was not. A statement without a theorem is not a claim that the\n\
             function is unsafe. -/\n\n{}",
            self.prelude
        );
        let mut summary = vec![];
        for name in &self.order {
            let e = &self.entries[name];
            let id = &e.id;
            let why = match outcomes.get(name) {
                Some(Outcome::Theorem) => {
                    let assumes: Vec<String> = self
                        .assumes(name)
                        .into_iter()
                        .map(|s| {
                            let g = self.order.iter().find(|g| {
                                format!("stmt_{}", self.entries[*g].id) == s
                                    && matches!(outcomes.get(*g), Some(Outcome::Theorem))
                            });
                            match g {
                                Some(g) => format!("{s} (proved: safe_{})", self.entries[g].id),
                                None => format!("{s} (statement only)"),
                            }
                        })
                        .collect();
                    let _ = write!(o, "{}\n{}\n", check(name), self.theorem(name)?);
                    let scope = if e.partial {
                        " partial: termination is not proved"
                    } else {
                        ""
                    };
                    summary.push(if assumes.is_empty() {
                        format!("THEOREM    safe_{id} : stmt_{id}   [{name}]{scope}")
                    } else {
                        format!(
                            "THEOREM    safe_{id} : stmt_{id}   [{name}]{scope} assuming {}",
                            assumes.join(", ")
                        )
                    });
                    summary.push(format!("    {}", e.stmt));
                    continue;
                }
                Some(Outcome::Statement(why)) => why.clone(),
                None if e.callees.is_some() => {
                    "accepted by the checker, no proof attempted in this run".into()
                }
                None => e.status.clone(),
            };
            summary.push(format!("STATEMENT  stmt_{id}   [{name}] {why}"));
            summary.push(format!("    {}", e.stmt));
        }
        let _ = write!(o, "/-\n{}\n-/\n", in_comment(&summary.join("\n")));
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let path = dir.join(format!("{stem}.release.lean"));
        std::fs::write(&path, o).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok((path, summary))
    }
}

/// Print the axioms of `theorem`, on a line of its own kind (the audit of `chk_` reads exactly
/// one report of its kind).
pub(crate) fn axiom_command(theorem: &str) -> String {
    format!(
        r#"
run_cmd do
  let name := `{theorem}
  let .thmInfo _ ← Lean.getConstInfo name
    | throwError "expected a theorem: {{name}}"
  let axioms ← Lean.collectAxioms name
  IO.println ("{AXIOM_REPORT}" ++ (Lean.toJson (axioms.map Lean.Name.toString)).compress)
"#
    )
}

/// The axioms the release audit printed.
pub(crate) fn reported_axioms(out: &str) -> Option<Vec<String>> {
    let line = out.lines().find_map(|l| l.strip_prefix(AXIOM_REPORT))?;
    serde_json::from_str(line).ok()
}

/// The source line of a Lean message header `FILE:LINE:COL: …`, if `line` is one.
fn message_line(line: &str, file: &str) -> Option<usize> {
    let rest = line.strip_prefix(file)?.strip_prefix(':')?;
    let (l, rest) = rest.split_once(':')?;
    let (c, _) = rest.split_once(':')?;
    c.parse::<usize>().ok()?;
    l.parse().ok()
}

/// Lean's output, split at source line `base_lines`: the output about the lines up to it (the
/// record and `chk_`), and the messages about the release part after it. A message is its
/// header line and the lines up to the next header.
pub(crate) fn split_output(out: &str, file: &str, base_lines: usize) -> (String, String) {
    let (mut base, mut release) = (String::new(), String::new());
    let mut in_release = false;
    for line in out.lines() {
        if let Some(l) = message_line(line, file) {
            in_release = l > base_lines;
        } else if line.starts_with("NOCOMPILER_") {
            in_release = line.starts_with(AXIOM_REPORT);
        }
        let to = if in_release { &mut release } else { &mut base };
        to.push_str(line);
        to.push('\n');
    }
    (base, release)
}

/// The release fields of a result row.
pub(crate) fn row(plan: &Plan, name: &str, outcome: &Outcome) -> Value {
    let e = &plan.entries[name];
    let id = &e.id;
    match outcome {
        Outcome::Theorem => json!({
            "kind": "theorem",
            "theorem": format!("safe_{id}"),
            "statement": format!("stmt_{id}"),
            "lean": e.stmt,
            "assumes": plan.assumes(name),
        }),
        Outcome::Statement(why) => json!({
            "kind": "statement",
            "statement": format!("stmt_{id}"),
            "lean": e.stmt,
            "reason": why,
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn output_is_split_at_the_release_part() {
        let out = "x.lean:3:1: warning: w\n  more\nNOCOMPILER_AXIOMS {}\nx.lean:9:2: error: bad\n  error detail\nNOCOMPILER_RELEASE_AXIOMS [\"propext\"]\n";
        let (base, release) = split_output(out, "x.lean", 5);
        assert_eq!(
            base,
            "x.lean:3:1: warning: w\n  more\nNOCOMPILER_AXIOMS {}\n"
        );
        assert!(release.starts_with("x.lean:9:2: error: bad\n  error detail\n"));
        assert_eq!(reported_axioms(&release), Some(vec!["propext".to_string()]));
        assert_eq!(reported_axioms(&base), None);
    }
}
