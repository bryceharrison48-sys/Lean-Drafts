import Proofs.InvariantCorrespondence

/-!
# Foundation: Some and Every, Occurrence, and the Forced Correspondence

- `exactly_one_iff_never_differ`, `none_iff_always_differ`, `more_than_one_sometimes_differ`:
  whether "some" and "every" differ decides between one, none, and more than one;
  `exactly_one_iff_present_and_never_differ` holds even when "every" requires an instance.
- `zero_is_definite`, `one_is_definite`: `0` and `1` are each exactly one thing.
- `no_count_without_limit`, `no_single_limit_for_all`: every count has a limit and no one
  limit serves them all, so no count is Infinity; Infinity itself is never defined.
- `adding_one_changes_every_candidate`, `unchanged_iff_zero_mul`,
  `endless_equal_terms_total`: any number offered as Infinity is changed by `1`.
- `strongest_common_consequence`, `only_occurrence_survives`, `zero_mul_keeps_only_occurrence`:
  when every other distinction is removed, only whether something occurs remains.
- `presence_one_absence_zero`, `correspondence_iff_one_ne_zero`: presence and absence are
  forced to be `1` and `0`, exactly when `1 ≠ 0`.
-/

universe u v

namespace InvariantMechanics.Foundation

open AddCancelSemiring

/-! ## 1. Some and Every -/

/-- Some instance of `P` has `Q`. -/
def SomeHas {X : Type u} (P Q : X → Prop) : Prop := ∃ x : X, P x ∧ Q x

/-- Every instance of `P` has `Q`: there is no exception. -/
def EveryHas {X : Type u} (P Q : X → Prop) : Prop := ∀ x : X, P x → Q x

/-- Exactly one instance of `P` exists. -/
def ExactlyOne {X : Type u} (P : X → Prop) : Prop := ∃ x : X, P x ∧ ∀ y : X, P y → y = x

/-- Exactly one instance exists iff "some" and "every" never differ. -/
theorem exactly_one_iff_never_differ {X : Type u} (P : X → Prop) :
    ExactlyOne P ↔ ∀ Q : X → Prop, (SomeHas P Q ↔ EveryHas P Q) :=
  ⟨fun ⟨a, ha, hu⟩ _ =>
     ⟨fun ⟨x, hx, hq⟩ y hy => ((hu y hy).trans (hu x hx).symm) ▸ hq, fun h => ⟨a, ha, h a ha⟩⟩,
   fun h => match (h (fun _ => True)).mpr (fun _ _ => True.intro) with
     | ⟨a, ha, _⟩ => ⟨a, ha, fun y hy => (h (fun z => z = a)).mp ⟨a, ha, rfl⟩ y hy⟩⟩

/-- No instance exists iff "some" and "every" always differ. -/
theorem none_iff_always_differ {X : Type u} (P : X → Prop) :
    (∀ x : X, ¬ P x) ↔ ∀ Q : X → Prop, ¬ (SomeHas P Q ↔ EveryHas P Q) :=
  ⟨fun h _ hiff => match hiff.mpr (fun x hx => absurd hx (h x)) with
     | ⟨x, hx, _⟩ => h x hx,
   fun h x hx => h P ⟨fun _ _ hy => hy, fun _ => ⟨x, hx, hx⟩⟩⟩

/-- Two different instances make "some" and "every" agree on one property and differ on another. -/
theorem more_than_one_sometimes_differ {X : Type u} (P : X → Prop) (x y : X)
    (hx : P x) (hy : P y) (hxy : y ≠ x) :
    (∃ Q : X → Prop, SomeHas P Q ↔ EveryHas P Q) ∧
    (∃ Q : X → Prop, ¬ (SomeHas P Q ↔ EveryHas P Q)) :=
  ⟨⟨P, fun _ _ h => h, fun _ => ⟨x, hx, hx⟩⟩,
   ⟨fun z => z = x, fun h => hxy (h.mp ⟨x, hx, rfl⟩ y hy)⟩⟩

/-- The characterization of exactly one when "every" also requires an instance. -/
theorem exactly_one_iff_present_and_never_differ {X : Type u} (P : X → Prop) :
    ExactlyOne P ↔
      (∃ x : X, P x) ∧ ∀ Q : X → Prop, (SomeHas P Q ↔ (∃ x : X, P x) ∧ EveryHas P Q) :=
  ⟨fun ⟨a, ha, hu⟩ => ⟨⟨a, ha⟩, fun _ =>
     ⟨fun ⟨x, hx, hq⟩ => ⟨⟨a, ha⟩, fun y hy => ((hu y hy).trans (hu x hx).symm) ▸ hq⟩,
      fun h => ⟨a, ha, h.2 a ha⟩⟩⟩,
   fun ⟨⟨a, ha⟩, h⟩ =>
     ⟨a, ha, fun y hy => ((h (fun z => z = a)).mp ⟨a, ha, rfl⟩).2 y hy⟩⟩

/-! ## 2. Zero and One Are Definite; No Count Is Without Limit -/

/-- Exactly one number changes nothing when added. -/
theorem zero_is_definite {R : Type u} (S : AddCancelSemiring R) :
    ExactlyOne (fun z : R => ∀ a : R, S.add a z = a) :=
  ⟨S.zero, S.add_zero, fun z hz => (no_change_iff_zero S S.zero z).mp (hz S.zero)⟩

/-- Exactly one number changes nothing when it multiplies. -/
theorem one_is_definite {R : Type u} (S : AddCancelSemiring R) :
    ExactlyOne (fun u : R => ∀ a : R, S.mul u a = a) :=
  ⟨S.one, S.one_mul, fun u hu => (S.mul_one u).symm.trans (hu S.one)⟩

/-- No count is without a limit. -/
theorem no_count_without_limit : ∀ n : PosNat, ¬ ∀ b : PosNat, ¬ PosNat.PosLt n b :=
  fun n h => h (PosNat.succ n) PosNat.PosLt.base

/-- No single limit serves every count. -/
theorem no_single_limit_for_all : ¬ ∃ b : PosNat, ∀ n : PosNat, PosNat.PosLt n b :=
  fun ⟨b, h⟩ => PosNat.posLt_irrefl b (h b)

/-- When `1 ≠ 0`, adding `1` changes every number. -/
theorem adding_one_changes_every_candidate {R : Type u} (S : AddCancelSemiring R)
    (h10 : S.one ≠ S.zero) (w : R) : S.add w S.one ≠ w :=
  fun h => h10 ((no_change_iff_zero S w S.one).mp h)

/-- `s` is unchanged by adding `a` iff `0 * s = a`, and iff `a = 0`. -/
theorem unchanged_iff_zero_mul {R : Type u} (S : AddCancelSemiring R) (s a : R) :
    (S.add s a = s ↔ S.mul S.zero s = a) ∧ (S.add s a = s ↔ a = S.zero) :=
  ⟨⟨fun h => (zero_mul_forced S s).trans ((no_change_iff_zero S s a).mp h).symm,
    fun h => (no_change_iff_zero S s a).mpr (h.symm.trans (zero_mul_forced S s))⟩,
   no_change_iff_zero S s a⟩

/-- If unending lists have totals from which a first term can be taken, every number is `0`. -/
theorem endless_equal_terms_total {R : Type u} (S : AddCancelSemiring R)
    (total : (Nat → R) → R)
    (hfirst : ∀ x : Nat → R, total x = S.add (x 0) (total (fun n => x (n + 1)))) (a : R) :
    a = S.zero :=
  (no_change_iff_zero S (total (fun _ => a)) a).mp
    ((S.add_comm _ _).trans (hfirst (fun _ => a)).symm)

/-! ## 3. Only Occurrence Survives -/

/-- Something in `H` occurs. -/
def Occurs {U : Type u} (H : U → Prop) : Prop := ∃ e : U, H e

/-- What follows from every occurrence is exactly what follows from there being one. -/
theorem strongest_common_consequence {U : Type u} (H : U → Prop) (Q : Prop) :
    (∀ e : U, H e → Q) ↔ (Occurs H → Q) :=
  ⟨fun h ⟨e, he⟩ => h e he, fun h e he => h ⟨e, he⟩⟩

/-- The distinct descriptions given by `f` to the occurrences in `H`. -/
def Described {U : Type u} {V : Type v} (f : U → V) (H : U → Prop) : V → Prop :=
  fun y => ∃ x : U, H x ∧ f x = y

/-- `I` is unchanged by every redescription iff it depends only on whether something occurs. -/
theorem only_occurrence_survives {U : Type u} {Y : Type v} (z : U) (I : (U → Prop) → Y)
    (hext : ∀ H K : U → Prop, (∀ x, H x ↔ K x) → I H = I K) :
    (∀ (f : U → U) (H : U → Prop), I (Described f H) = I H) ↔
      (∀ H K : U → Prop, (Occurs H ↔ Occurs K) → I H = I K) :=
  ⟨fun h H K hHK =>
     (h (fun _ => z) H).symm.trans ((hext _ _ fun _ =>
       ⟨fun ⟨x, hx, e⟩ => match hHK.mp ⟨x, hx⟩ with | ⟨w, hw⟩ => ⟨w, hw, e⟩,
        fun ⟨x, hx, e⟩ => match hHK.mpr ⟨x, hx⟩ with | ⟨w, hw⟩ => ⟨w, hw, e⟩⟩).trans
       (h (fun _ => z) K)),
   fun h f _ => h _ _ ⟨fun ⟨_, x, hx, _⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨f x, x, hx, rfl⟩⟩⟩

/-- Multiplying by `0` leaves the single result `0` when something occurs, and none otherwise. -/
theorem zero_mul_keeps_only_occurrence {R : Type u} (S : AddCancelSemiring R)
    (H : R → Prop) (y : R) :
    Described (S.mul S.zero) H y ↔ Occurs H ∧ y = S.zero :=
  ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e.symm.trans (zero_mul_forced S x)⟩,
   fun ⟨⟨x, hx⟩, e⟩ => ⟨x, hx, (zero_mul_forced S x).trans e.symm⟩⟩

/-! ## 4. The Forced Correspondence -/

/-- `f` gives presence and absence values under which "both present" is multiplication. -/
def Corresponds {R : Type u} (D : SignedDomain R) (f : Bool → R) : Prop :=
  ∀ p q : Bool, f (p && q) = D.mul (f p) (f q)

/-- A number equal to its own square is `0` or `1`. -/
theorem zero_or_one_of_mul_self {R : Type u} (D : SignedDomain R) {x : R}
    (h : D.mul x x = x) : x = D.zero ∨ x = D.one := by
  have hz : D.mul x (D.toSignedRing.sub x D.one) = D.zero := by
    change D.mul x (D.add x (D.neg D.one)) = D.zero
    rw [D.left_distrib, h, D.toSignedRing.mul_neg, D.mul_one]
    exact D.add_neg x
  exact (D.no_zero_divisors _ _ hz).imp id (D.toSignedRing.sub_eq_zero_iff x D.one).mp

/-- A correspondence that keeps presence and absence distinct sends them to `1` and `0`. -/
theorem presence_one_absence_zero {R : Type u} (D : SignedDomain R) (f : Bool → R)
    (hf : Corresponds D f) (hne : f true ≠ f false) : f true = D.one ∧ f false = D.zero := by
  cases zero_or_one_of_mul_self D (hf true true).symm with
  | inl t0 =>
    have f0 : f false = D.zero := (hf false true).trans
      ((congrArg (D.mul (f false)) t0).trans (D.toSignedRing.mul_zero_forced _))
    exact absurd (t0.trans f0.symm) hne
  | inr t1 =>
    cases zero_or_one_of_mul_self D (hf false false).symm with
    | inl f0 => exact ⟨t1, f0⟩
    | inr f1 => exact absurd (t1.trans f1.symm) hne

/-- Presence and absence can be kept distinct in arithmetic iff `1 ≠ 0`. -/
theorem correspondence_iff_one_ne_zero {R : Type u} (D : SignedDomain R) :
    (∃ f : Bool → R, Corresponds D f ∧ f true ≠ f false) ↔ D.one ≠ D.zero := by
  constructor
  · intro ⟨f, hf, hne⟩ h
    have ⟨a, b⟩ := presence_one_absence_zero D f hf hne
    exact hne (a.trans (h.trans b.symm))
  · intro h
    refine ⟨fun b => cond b D.one D.zero, fun p q => ?_, h⟩
    cases p with
    | true => exact (D.one_mul _).symm
    | false => exact (D.toSignedRing.zero_mul_forced _).symm

end InvariantMechanics.Foundation

#print axioms InvariantMechanics.Foundation.exactly_one_iff_never_differ
#print axioms InvariantMechanics.Foundation.none_iff_always_differ
#print axioms InvariantMechanics.Foundation.more_than_one_sometimes_differ
#print axioms InvariantMechanics.Foundation.exactly_one_iff_present_and_never_differ
#print axioms InvariantMechanics.Foundation.zero_is_definite
#print axioms InvariantMechanics.Foundation.one_is_definite
#print axioms InvariantMechanics.Foundation.no_count_without_limit
#print axioms InvariantMechanics.Foundation.no_single_limit_for_all
#print axioms InvariantMechanics.Foundation.adding_one_changes_every_candidate
#print axioms InvariantMechanics.Foundation.unchanged_iff_zero_mul
#print axioms InvariantMechanics.Foundation.endless_equal_terms_total
#print axioms InvariantMechanics.Foundation.strongest_common_consequence
#print axioms InvariantMechanics.Foundation.only_occurrence_survives
#print axioms InvariantMechanics.Foundation.zero_mul_keeps_only_occurrence
#print axioms InvariantMechanics.Foundation.zero_or_one_of_mul_self
#print axioms InvariantMechanics.Foundation.presence_one_absence_zero
#print axioms InvariantMechanics.Foundation.correspondence_iff_one_ne_zero
