# Lean-Drafts
Lean theorem drafting

## Contents

| File | Subject |
|---|---|
| `Proofs/InvariantMechanics/EndlessLine.lean` | The hypothetical endless line: no identifiable point, forced numbering, and its value |
| `Proofs/InvariantMechanics/Existence.lean` | Existence, bounded distinction, no maximal element |
| `Proofs/InvariantMechanics/Foundation.lean` | Some and every, zero and one as definite, occurrence, and the forced correspondence |
| `Proofs/InvariantMechanics/GodelMirrorAndOccurrences.lean` | Slot exclusion, self-reference, Gödel I and II, occurrence vs. content |
| `Proofs/InvariantMechanics/MainResults.lean` | The main results, each stated as written on paper |
| `Proofs/InvariantMechanics/OccurrenceAndTime.lean` | Occurrence count, displacement, and elapsed time |
| `Proofs/InvariantMechanics/OneAccepted.lean` | One accepted thing: conclusions, belief, existence, arithmetic, and reasons |
| `Proofs/InvariantMechanics/QuantityNonManifestation.lean` | Zero-free counting and why 0 and infinity fail the quantity criteria |
| `Proofs/InvariantMechanics/SingularDistinction.lean` | Input-blindness identifying 0, Unity, single occurrence, and step order |
| `Proofs/ZeroAndInfinityCore.lean` | Zero, infinity, and zero-free counting |
| `Proofs/ZeroDim.lean` | Zero-dimensional collapse |
| `Proofs/OneDim.lean` | One-dimensional structure and its obstructions |
| `Proofs/InvariantCorrespondence.lean` | Combined formalization with concrete models |
| `Proofs/Basic.lean`, `Proofs/NumberTheory.lean` | Small setup examples |

## Adding a proof

Put the `.lean` file anywhere inside `Proofs/`. Every file there is built
automatically, so GitHub Actions reports an error if a proof does not check.

## Building locally

```bash
lake exe cache get
lake build --wfail
```
