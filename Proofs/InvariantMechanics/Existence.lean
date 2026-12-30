/-!
# Existence, Bounded Distinction, and Abstract Confinement

Foundational zero-dependency formalization establishing:
- constructive refutation of total absence (`Nothing`) from any occurring act;
- simultaneous exclusion of `Nothing` and universal saturation by a single
  present, bounded instance (`BoundedDistinction`);
- collapse of `BoundedDistinction` under both empty and universal predicates;
- non-existence of proofs of `Nothing` or `UnboundedProvability` within any
  sound, presence-bearing, consistent proof relation, paired with a constructive
  non-vacuity witness;
- unbounded continuation and non-existence of a maximal element under any strict
  step on a strict partial order.

## Implementation Notes

Written strictly in Lean 4 Core (`Init` prelude only) with zero imports, zero
tactics, zero `sorry`, and zero reliance on `Classical.choice`, `propext`, or
`Quot.sound`.
-/

universe u

namespace InvariantMechanics.Existence

/-- Total absence of any present instance on `α`. -/
def Nothing {α : Type u} (Present : α → Prop) : Prop :=
  ∀ x : α, ¬ Present x

/-- A predicate `D` exhibits bounded distinction when at least one element
    satisfies `D` and at least one element lies outside `D`. -/
def BoundedDistinction {α : Type u} (D : α → Prop) : Prop :=
  (∃ a : α, D a) ∧ (∃ b : α, ¬ D b)

/-- Every proposition admits a witnessing proof in `α`. -/
def UnboundedProvability {α : Type u} (Proves : α → Prop → Prop) : Prop :=
  ∀ φ : Prop, ∃ p : α, Proves p φ

/-- Any occurring act that entails presence witnesses existence and refutes `Nothing`. -/
theorem exists_and_not_nothing_of_act {α : Type u}
    (Present Act : α → Prop) (h_act : ∀ x, Act x → Present x)
    (a : α) (ha : Act a) :
    (∃ x : α, Present x) ∧ ¬ Nothing Present :=
  ⟨⟨a, h_act a ha⟩, fun h_void => h_void a (h_act a ha)⟩

/-- A present element `a` satisfying `D` paired with an excluded element `b`
    refutes `Nothing`, establishes `BoundedDistinction D`, refutes universal
    saturation (`∀ x, D x`), and forces `a ≠ b`. -/
theorem definite_instance_excludes_extremes {α : Type u}
    (Present D : α → Prop) (a b : α)
    (h_pres : Present a) (h_in : D a) (h_out : ¬ D b) :
    ¬ Nothing Present ∧ BoundedDistinction D ∧ ¬ (∀ x : α, D x) ∧ a ≠ b :=
  ⟨fun h_void => h_void a h_pres,
   ⟨⟨a, h_in⟩, ⟨b, h_out⟩⟩,
   fun h_univ => h_out (h_univ b),
   fun h_eq   => h_out (Eq.mp (congrArg D h_eq) h_in)⟩

/-- Both total emptiness (`∀ x, ¬ D x`) and universal saturation (`∀ x, D x`)
    refute `BoundedDistinction D`. -/
theorem not_boundedDistinction_of_empty_or_univ {α : Type u} (D : α → Prop) :
    ((∀ x : α, ¬ D x) → ¬ BoundedDistinction D) ∧
    ((∀ x : α, D x) → ¬ BoundedDistinction D) :=
  ⟨fun h_empty ⟨⟨a, ha⟩, _⟩ => h_empty a ha,
   fun h_univ  ⟨_, ⟨b, hb⟩⟩ => hb (h_univ b)⟩

/-- In any sound proof relation whose proofs must be present, `Nothing` admits no proof. -/
theorem not_exists_proof_of_nothing {α : Type u}
    (Present : α → Prop) (Proves : α → Prop → Prop)
    (h_pres  : ∀ p φ, Proves p φ → Present p)
    (h_sound : ∀ p φ, Proves p φ → φ) :
    ¬ ∃ p : α, Proves p (Nothing Present) :=
  fun ⟨p, hp⟩ =>
    h_sound p (Nothing Present) hp p (h_pres p (Nothing Present) hp)

/-- In any sound proof relation excluding `False`, `UnboundedProvability` admits no proof. -/
theorem not_exists_proof_of_unbounded_provability {α : Type u}
    (Proves : α → Prop → Prop)
    (h_sound : ∀ p φ, Proves p φ → φ)
    (h_cons  : ¬ ∃ p : α, Proves p False) :
    ¬ ∃ p : α, Proves p (UnboundedProvability Proves) :=
  fun ⟨p, hp⟩ =>
    h_cons (h_sound p (UnboundedProvability Proves) hp False)

/-- Constructive non-vacuity witness certifying that the presence, soundness, and
    consistency premises are jointly satisfiable in every universe `u`. -/
theorem proof_hypotheses_satisfiable :
    ∃ (Present : PUnit.{u + 1} → Prop) (Proves : PUnit.{u + 1} → Prop → Prop),
      (∀ p φ, Proves p φ → Present p) ∧
      (∀ p φ, Proves p φ → φ) ∧
      (¬ ∃ p, Proves p False) :=
  ⟨fun _ => True,
   fun _ φ => φ,
   fun _ _ _ => True.intro,
   fun _ _ h => h,
   fun ⟨_, h⟩ => h⟩

/-- Under any strict step (`∀ x, lt x (step x)`) on an irreflexive, transitive relation,
    every element is strictly exceeded and no element can be maximal. -/
theorem unbounded_and_no_maximal_of_strict_step {α : Type u}
    (lt : α → α → Prop) (step : α → α)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_trans  : ∀ a b c, lt a b → lt b c → lt a c)
    (h_step   : ∀ x, lt x (step x)) :
    (∀ x : α, ∃ y : α, lt x y) ∧ ¬ ∃ m : α, ∀ x : α, x = m ∨ lt x m :=
  ⟨fun x => ⟨step x, h_step x⟩,
   fun ⟨m, h_max⟩ =>
     match h_max (step m) with
     | Or.inl h_eq => h_irrefl m (Eq.mp (congrArg (lt m) h_eq) (h_step m))
     | Or.inr h_lt => h_irrefl m (h_trans m (step m) m (h_step m) h_lt)⟩

end InvariantMechanics.Existence
