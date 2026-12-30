# Lean 4 Formalization & Theorem Proving Instructions

This repository is a formal Lean 4 mathematical proving environment.
Specialized workflow skills live in `.github/skills/<name>/SKILL.md`.
When auditing statements, writing proofs, or fixing elaboration errors, read the corresponding `SKILL.md` file in `.github/skills/` before acting.

## 1. Statement Fidelity & Rigor
- **Exact Source-to-Statement Fidelity:** Formalize mathematical statements *exactly* as specified. Never alter hypotheses, weaken bounds, add vacuous `True` conclusions, or invent unrequested corollaries.
- **Forbidden Escape Hatches:** `sorry`, `admit`, `axiom`, and `native_decide` are strictly prohibited unless explicitly authorized in the prompt. Every theorem must compile cleanly against standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Distinguish Drafts from Verified Proofs:** Keep unverified or experimental scratch work quarantined in draft files or PR branches. Never merge or claim completion until a theorem is compiler-verified.

## 2. Proof Style & Cloud Performance
- **Minimalist Tactic Discipline:** Prefer fast, deterministic tactics (`rfl`, `omega`, `linarith`, `ring`, `norm_num`, `decide`, `simp only [...]`, `exact`). Avoid broad `simp` calls that cause memory or CPU timeouts in cloud environments.
- **Constructive Priority:** Prioritize constructive proofs and exact arithmetic before invoking classical choice.
- **Proof Decomposition:** Keep proofs concise (ideally under 50 lines). Split large `calc` blocks, induction steps, or case analyses into small, focused `private lemma` helpers.
- **Zero Prose Output:** When generating or fixing Lean code, output only valid Lean 4 code, exact terminal commands, and compiler diagnostics—no conversational filler or unrequested docstrings.

## 3. Verification & Workspace Boundaries
- **Compile-Before-Report:** Verify every `.lean` edit with `lake build` (or `lake env lean <file>`) and check `#print axioms <theorem_name>` before reporting completion.
- **Sequential Single-Agent Control:** Execute tasks sequentially within the active workspace. Do not spawn background agents, modify configuration/instruction files unless asked, or touch local system paths outside the repository.
- **Authorization:** Repository commits, branch pushes, and visibility changes follow explicit user authorization.
