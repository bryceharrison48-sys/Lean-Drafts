import Proofs.InvariantCorrespondence

/-!
# One Accepted Thing

- `conclusion_iff_something_accepted`: conclusions exist exactly when something is accepted.
- `one_definite_excludes_both`: one thing held without its opposite excludes both
  accepting nothing and accepting everything; `one_claim_excludes_both` and
  `one_thing_excludes_both` read it for belief and for existence.
- `one_ne_zero_must_be_accepted`: the laws of a signed domain settle neither `1 ≠ 0`
  nor `1 = 0`; `one_accepted_fixes_arithmetic`: accepting `1 ≠ 0` yields the six locks.
- `no_absent_reason`, `no_reason_for_all_existence`,
  `not_everything_present_has_a_reason`: reasons are themselves present, so none
  stands behind existence as a whole.
-/

universe u v

namespace InvariantMechanics.OneAccepted

/-! ## 1. Accepting Nothing -/

/-- Conclusions reached from `Accepted` by rules that each use at least one premise;
    a rule with no premise is itself an acceptance and belongs in `Accepted`. -/
inductive Concludes {F : Type u} (Accepted : F → Prop) (Rule : F → List F → F → Prop) :
    F → Prop where
  | start {c : F} : Accepted c → Concludes Accepted Rule c
  | step {p : F} {ps : List F} {c : F} : Rule p ps c → Concludes Accepted Rule p →
      (∀ q, q ∈ ps → Concludes Accepted Rule q) → Concludes Accepted Rule c

/-- Every conclusion rests on something accepted. -/
theorem accepted_of_concludes {F : Type u} {Accepted : F → Prop}
    {Rule : F → List F → F → Prop} {c : F} (h : Concludes Accepted Rule c) :
    ∃ a : F, Accepted a := by
  induction h with
  | start ha => exact ⟨_, ha⟩
  | step _ _ _ ih _ => exact ih

/-- Something can be concluded exactly when something is accepted. -/
theorem conclusion_iff_something_accepted {F : Type u} (Accepted : F → Prop)
    (Rule : F → List F → F → Prop) :
    (∃ c : F, Concludes Accepted Rule c) ↔ ∃ a : F, Accepted a :=
  ⟨fun ⟨_, h⟩ => accepted_of_concludes h, fun ⟨a, ha⟩ => ⟨a, Concludes.start ha⟩⟩

/-! ## 2. One Definite Thing Excludes Both Extremes -/

/-- One thing held without its opposite excludes holding nothing and holding everything. -/
theorem one_definite_excludes_both {F : Type u} (opp : F → F) (Holds : F → Prop) (p : F)
    (hp : Holds p) (hdef : ¬ Holds (opp p)) :
    (¬ ∀ f : F, ¬ Holds f) ∧ (¬ ∀ f : F, Holds f) :=
  ⟨fun hnone => hnone p hp, fun hall => hdef (hall (opp p))⟩

/-- Belief: one accepted claim, its negation not accepted, excludes both extremes. -/
theorem one_claim_excludes_both (Accepts : Prop → Prop) (P : Prop)
    (hP : Accepts P) (hdef : ¬ Accepts (¬ P)) :
    (¬ ∀ Q : Prop, ¬ Accepts Q) ∧ (¬ ∀ Q : Prop, Accepts Q) :=
  one_definite_excludes_both Not Accepts P hP hdef

/-- Existence: of any one thing, neither nothing is true nor everything is true. -/
theorem one_thing_excludes_both {X : Type u} (a : X) :
    (¬ ∀ P : X → Prop, ¬ P a) ∧ (¬ ∀ P : X → Prop, P a) :=
  one_definite_excludes_both (fun P x => ¬ P x) (fun P => P a) (fun _ => True)
    True.intro (fun h => h True.intro)

/-! ## 3. Arithmetic's Own Accepted One -/

/-- The laws of a signed domain settle neither `1 ≠ 0` nor `1 = 0`. -/
theorem one_ne_zero_must_be_accepted :
    (¬ ∀ (R : Type) (D : SignedDomain R), D.one ≠ D.zero) ∧
    (¬ ∀ (R : Type) (D : SignedDomain R), D.one = D.zero) :=
  ⟨fun h => h Unit ZeroRing.signedDomain rfl,
   fun h => ZCore.one_ne_zero (h ZCore ZCore.signedDomain)⟩

/-- Accepting `1 ≠ 0` yields all six locks. -/
theorem one_accepted_fixes_arithmetic {R : Type u} (A : AssocSemiring R)
    (h : A.one ≠ A.zero) :
    A.add A.one A.one ≠ A.one ∧
    AddCancelSemiring.HasMulSingularity A.toAddCancelSemiring ∧
    AddCancelSemiring.ZeroIsSingularity A.toAddCancelSemiring ∧
    (∀ ω, A.add ω A.one ≠ ω) ∧
    (∀ ω, A.mul A.zero ω ≠ A.one) ∧
    AssocSemiring.RecipSubdivNonzero A :=
  match AssocSemiring.nonnegative_seven_way_lock A with
  | ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ =>
      ⟨h₁.mpr h, h₂.mpr h, h₃.mpr h, h₄.mpr h, h₅.mpr h, h₆.mpr h⟩

/-! ## 4. Reasons Are Already Something -/

/-- When every reason is present, no absent thing is a reason for anything. -/
theorem no_absent_reason {X : Type u} {Y : Type v} (Present : X → Prop)
    (Reason : X → Y → Prop) (hpres : ∀ r y, Reason r y → Present r) :
    ¬ ∃ r : X, ¬ Present r ∧ ∃ y : Y, Reason r y :=
  fun ⟨r, habs, y, hr⟩ => habs (hpres r y hr)

/-- When every reason is present and none is its own reason, nothing is the reason
    for everything present. -/
theorem no_reason_for_all_existence {X : Type u} (Present : X → Prop)
    (Reason : X → X → Prop) (hpres : ∀ r x, Reason r x → Present r)
    (hself : ∀ x, ¬ Reason x x) (a : X) (ha : Present a) :
    ¬ ∃ r : X, ∀ x : X, Present x → Reason r x :=
  fun ⟨r, hr⟩ => hself r (hr r (hpres r a (hr a ha)))

private theorem absent_of_acc {X : Type u} (Present : X → Prop) (Reason : X → X → Prop)
    (hpres : ∀ r x, Reason r x → Present r)
    (hall : ∀ x : X, Present x → ∃ r : X, Reason r x) {x : X} (h : Acc Reason x) :
    ¬ Present x := by
  induction h with
  | intro x _ ih =>
    intro hx
    exact match hall x hx with
      | ⟨r, hr⟩ => ih r hr (hpres r x hr)

/-- When every reason is present and no chain of reasons runs back without end, not
    everything present has a reason. -/
theorem not_everything_present_has_a_reason {X : Type u} (Present : X → Prop)
    (Reason : X → X → Prop) (hpres : ∀ r x, Reason r x → Present r)
    (hwf : WellFounded Reason) (a : X) (ha : Present a) :
    ¬ ∀ x : X, Present x → ∃ r : X, Reason r x :=
  fun hall => absent_of_acc Present Reason hpres hall (hwf.apply a) ha

end InvariantMechanics.OneAccepted

#print axioms InvariantMechanics.OneAccepted.accepted_of_concludes
#print axioms InvariantMechanics.OneAccepted.conclusion_iff_something_accepted
#print axioms InvariantMechanics.OneAccepted.one_definite_excludes_both
#print axioms InvariantMechanics.OneAccepted.one_claim_excludes_both
#print axioms InvariantMechanics.OneAccepted.one_thing_excludes_both
#print axioms InvariantMechanics.OneAccepted.one_ne_zero_must_be_accepted
#print axioms InvariantMechanics.OneAccepted.one_accepted_fixes_arithmetic
#print axioms InvariantMechanics.OneAccepted.no_absent_reason
#print axioms InvariantMechanics.OneAccepted.no_reason_for_all_existence
#print axioms InvariantMechanics.OneAccepted.not_everything_present_has_a_reason
