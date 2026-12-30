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

## 4. Purpose & Skill Routing
A formal Lean 4 mathematical workspace.
- Specialized workflow skills live in `.github/skills/<name>/SKILL.md`.
- When auditing statements, writing proofs, or fixing errors, read the corresponding `SKILL.md` file in `.github/skills/` before acting.

## 5. Hard Verification Rules
- **Zero Shortcuts:** Never use `sorry`, `admit`, `axiom`, or `constant`.
- **Axiom Hygiene:** Every theorem must compile cleanly against standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) verified via `#print axioms`.
- **Compile-Before-Report:** A result is verified only when `lake build` (or `lake env lean <file>`) exits with code `0` and zero warnings.
- **Controlled Scope:** Commit, push, and merge only on explicit user instruction. Never spawn unrequested background loops, watchers, or autonomous agents.

## 6. Exactness & Mathematical Standards
- **Strict Ban on Normalization & Approximations:** Never use normalization, renormalization, decimal/floating-point approximations, or statistical heuristics in statements, proofs, or checks.
- **Exact Representation:** Express every quantity exactly using integers, rationals, radicals, named constants, or closed-form symbolic expressions.
- **Deterministic Priority:** Strongly prioritize exact algebraic, combinatorial, and constructive arithmetic proofs over probabilistic or non-exact analytic estimates.
- **Universal Statements:** State results universally across quantified domains rather than testing finite numeric ranges, except where a finite check serves as a verified lemma step or exact counterexample.

## 7. Communication & Code Style
- **Discussion vs. Code:** In design discussions or reviews, write plainly, state your reasoning clearly, and point out flaws or disagreements directly.
- **Mathematics Stands on Its Own:** Once a proof compiles or a calculation is verified, output the Lean code and compiler check, then stop:
  - No promotional labels (`PROOF:`, `NOTE:`, `IMPORTANT:`).
  - No narrative filler, self-evident explanations, or unrequested commentary.
  - Keep declaration docstrings (`/-- ... -/`) concise—one sentence stating exact mathematical content.
- **Tactic & Comment Hygiene:** Prefer fast, deterministic tactics (`rfl`, `omega`, `linarith`, `ring`, `norm_num`, `decide`, `simp only [...]`). Keep `.lean` files free of prose or `TODO` clutter; use brief `--` inline comments only where needed to clarify non-obvious `calc` or tactic steps.
- **Proof Decomposition:** Split long proofs (over ~50 lines) into focused `private lemma` helpers to prevent cloud memory/CPU timeouts.
