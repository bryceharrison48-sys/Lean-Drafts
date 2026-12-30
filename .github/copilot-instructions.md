# Lean 4 Formalization & Proof Instructions

## 1. Purpose & Skill Routing
A formal Lean 4 mathematical workspace.
- Specialized workflow skills live in `.github/skills/<name>/SKILL.md`.
- When auditing statements, writing proofs, or fixing errors, read the corresponding `SKILL.md` file in `.github/skills/` before acting.

## 2. Hard Verification Rules
- **Zero Shortcuts:** Never use `sorry`, `admit`, `axiom`, or `constant`.
- **Axiom Hygiene:** Every theorem must compile cleanly against standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) verified via `#print axioms`.
- **Compile-Before-Report:** A result is verified only when `lake build` (or `lake env lean <file>`) exits with code `0` and zero warnings.
- **Controlled Scope:** Commit, push, and merge only on explicit user instruction. Never spawn unrequested background loops, watchers, or autonomous agents.

## 3. Exactness & Mathematical Standards
- **Strict Ban on Normalization & Approximations:** Never use normalization, renormalization, decimal/floating-point approximations, or statistical heuristics in statements, proofs, or checks.
- **Exact Representation:** Express every quantity exactly using integers, rationals, radicals, named constants, or closed-form symbolic expressions.
- **Deterministic Priority:** Strongly prioritize exact algebraic, combinatorial, and constructive arithmetic proofs over probabilistic or non-exact analytic estimates.
- **Universal Statements:** State results universally across quantified domains rather than testing finite numeric ranges, except where a finite check serves as a verified lemma step or exact counterexample.

## 4. Communication & Code Style
- **Discussion vs. Code:** In design discussions or reviews, write plainly, state your reasoning clearly, and point out flaws or disagreements directly.
- **Mathematics Stands on Its Own:** Once a proof compiles or a calculation is verified, output the Lean code and compiler check, then stop:
  - No promotional labels (`PROOF:`, `NOTE:`, `IMPORTANT:`).
  - No narrative filler, self-evident explanations, or unrequested commentary.
  - Keep declaration docstrings (`/-- ... -/`) concise—one sentence stating exact mathematical content.
- **Tactic & Comment Hygiene:** Prefer fast, deterministic tactics (`rfl`, `omega`, `linarith`, `ring`, `norm_num`, `decide`, `simp only [...]`). Keep `.lean` files free of prose or `TODO` clutter; use brief `--` inline comments only where needed to clarify non-obvious `calc` or tactic steps.
- **Proof Decomposition:** Split long proofs (over ~50 lines) into focused `private lemma` helpers to prevent cloud memory/CPU timeouts.
