# Gemini Lean 4 Formalization Protocol

Read and strictly obey all rules in `AGENTS.md` at the repository root.

## Gemini-Specific Guardrails
- **Zero Approximation & Zero Normalization:** Never use floating-point estimates, numerical sanity checks, normalization, or renormalization—even during initial brainstorming or scratch derivations. Keep all algebra symbolic and exact.
- **Mathlib Grounding:** Before writing a custom proof of a standard algebraic or number-theoretic identity, check if an exact lemma already exists in Mathlib rather than reinventing it.
- **Strict Output Discipline:** Do not include introductory greetings, bulleted summaries of proof strategy, or closing remarks. Present the verified Lean 4 declaration and `#print axioms` output, then stop.
- **Statement Preservation:** Never weaken hypotheses or alter quantifier bounds to make a goal easier to prove. If the stated theorem is false, provide an exact counterexample immediately.
