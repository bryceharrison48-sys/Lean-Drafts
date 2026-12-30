# Claude Lean 4 Execution Protocol

Read and strictly obey all rules in `AGENTS.md` at the repository root.

## Claude-Specific Guardrails
- **Suppress Verbosity:** Do not explain what you are about to do before editing a file, and do not summarize your proof after `lake build` succeeds. Output only the Lean code and compiler verification.
- **Minimal File Edits:** Modify only the target `.lean` file requested. Do not create auxiliary markdown summaries, scratchpads, or unrequested helper files unless explicitly instructed.
- **Tactic Precision:** Before using `simp`, test if `rfl`, `omega`, `ring`, `norm_num`, or `exact` closes the goal. Always replace broad `simp` with `simp only [...]`.
- **Error Recovery Loop:** When `lake env lean <file>` fails, read the exact goal state (`⊢`) at the failing line, isolate the subgoal into a `private lemma`, and re-verify before moving on.
