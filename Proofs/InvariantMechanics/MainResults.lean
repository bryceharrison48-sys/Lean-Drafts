import Proofs.InvariantMechanics.EndlessLine
import Proofs.InvariantMechanics.Foundation

/-!
# Main Results

Each theorem is stated in the form in which it is written on paper.

- `nothing_and_infinity`, `no_thing_is_nothing_or_infinity`, `no_last_member_excludes`:
  Nothing and Infinity cannot be proved, both are false, and no thing is either one.
- `absolute_invariance`, `common_description`: a feature unchanged by every description
  depends only on whether something occurs.
- `singular_distinction`: exactly one, none, and more than one, by "some" and "every".
- `four_rules`, `zero_and_one_identified`, `square_equal_iff`, `one_ne_zero_equivalents`,
  `one_eq_zero_iff_every_equation`: the properties of `0` and `1`.
- `existence_arithmetic`: counting one common description gives `1` or `0`, the count for
  "both" is the product, and no other two different numbers follow that rule.
- `no_distinction_one_iff`, `two_descriptions_iff`: two descriptions require a distinction.
- `solved_and_unsolved_iff`, `unsolved_only_at_zero`: zero as a singularity of multiplication.
- `no_greatest`, `none_greater_than_all`, `counts_have_limits`, `no_total_for_all_lists`:
  no number is greater than every number.
- `line_unmarked`, `line_numbering`, `line_two_marks`, `lineHalved`: the endless line.
-/

universe u v w

namespace InvariantMechanics.MainResults

open AddCancelSemiring EndlessLine Foundation

/-! ## 1. Nothing and Infinity -/

/-- `Nothing` implies that no proof exists and `Infinity` implies every statement; neither has
    a proof, both are false, and when something is proved some statement is not. -/
theorem nothing_and_infinity {A : Type u} (Proves : A → Prop → Prop)
    (sound : ∀ p φ, Proves p φ → φ) (Nothing Infinity : Prop)
    (hN : Nothing → ¬ ∃ p φ, Proves p φ) (hI : Infinity → ∀ φ : Prop, φ) :
    (¬ ∃ p, Proves p Nothing) ∧
    (¬ ∃ p, Proves p Infinity) ∧
    (((∃ p φ, Proves p φ) → ¬ Nothing) ∧ ¬ Infinity) ∧
    ((∃ p φ, Proves p φ) → ∃ φ : Prop, ¬ ∃ q, Proves q φ) :=
  ⟨fun ⟨p, hp⟩ => hN (sound p _ hp) ⟨p, _, hp⟩,
   fun ⟨p, hp⟩ => hI (sound p _ hp) False,
   ⟨fun e n => hN n e, fun h => hI h False⟩,
   fun _ => ⟨False, fun ⟨q, hq⟩ => sound q _ hq⟩⟩

/-- A thing refutes "no thing exists", and not every statement about it is true. -/
theorem no_thing_is_nothing_or_infinity {X : Type u} (x : X) :
    ¬ (∀ _ : X, False) ∧ ¬ ∀ P : X → Prop, P x :=
  ⟨fun h => h x, fun h => h (fun y => y ≠ x) rfl⟩

/-- Where every member has a later one, there are two different members. -/
theorem no_last_member_excludes {X : Type u} (lt : X → X → Prop) (irr : ∀ x, ¬ lt x x) (x : X)
    (h : ∀ x, ∃ y, lt x y) : ∃ a b : X, a ≠ b :=
  match h x with
  | ⟨y, hy⟩ => ⟨x, y, fun e => irr x (e ▸ hy)⟩

/-! ## 2. Absolute Invariance -/

/-- A feature is unchanged by every description iff it depends only on whether something
    occurs. -/
theorem absolute_invariance {U : Type u} {Y : Type v} (z : U) (I : (U → Prop) → Y)
    (hext : ∀ H K : U → Prop, (∀ x, H x ↔ K x) → I H = I K) :
    (∀ (f : U → U) (H : U → Prop), I (Described f H) = I H) ↔
      (∀ H K : U → Prop, (Occurs H ↔ Occurs K) → I H = I K) :=
  only_occurrence_survives z I hext

/-- One common description gives exactly one description when something occurs, and none
    otherwise. -/
theorem common_description {U : Type u} {V : Type v} (z : V) (H : U → Prop) :
    (Occurs H → ExactlyOne (Described (fun _ : U => z) H)) ∧
    (¬ Occurs H → ∀ y, ¬ Described (fun _ : U => z) H y) :=
  ⟨fun ⟨x, hx⟩ => ⟨z, ⟨x, hx, rfl⟩, fun _ ⟨_, _, e⟩ => e.symm⟩,
   fun h _ ⟨x, hx, _⟩ => h ⟨x, hx⟩⟩

/-! ## 3. The Principle of Singular Distinction -/

/-- "Some" and "every" never differ iff exactly one, always differ iff none, and both agree
    and differ when there is more than one. -/
theorem singular_distinction {X : Type u} (P : X → Prop) :
    (ExactlyOne P ↔ ∀ Q : X → Prop, (SomeHas P Q ↔ EveryHas P Q)) ∧
    ((∀ x, ¬ P x) ↔ ∀ Q : X → Prop, ¬ (SomeHas P Q ↔ EveryHas P Q)) ∧
    ((∃ x y, P x ∧ P y ∧ y ≠ x) →
      (∃ Q : X → Prop, SomeHas P Q ↔ EveryHas P Q) ∧
      ∃ Q : X → Prop, ¬ (SomeHas P Q ↔ EveryHas P Q)) :=
  ⟨exactly_one_iff_never_differ P, none_iff_always_differ P,
   fun ⟨x, y, hx, hy, h⟩ => more_than_one_sometimes_differ P x y hx hy h⟩

/-! ## 4. Zero and One -/

/-- Four rules of addition and multiplication. -/
structure FourRules (R : Type u) where
  zero     : R
  one      : R
  add      : R → R → R
  mul      : R → R → R
  add_zero : ∀ a, add a zero = a
  cancel   : ∀ a b c, add a b = add a c → b = c
  mul_add  : ∀ x a b, mul x (add a b) = add (mul x a) (mul x b)
  mul_one  : ∀ a, mul a one = a

/-- From the four rules: `x * 0 = 0`; `w + a = w ↔ a = 0`; and `w * 0 = 1` makes every
    element `0`. -/
theorem four_rules {R : Type u} (A : FourRules R) :
    (∀ x, A.mul x A.zero = A.zero) ∧
    (∀ w a, A.add w a = w ↔ a = A.zero) ∧
    ((∃ w, A.mul w A.zero = A.one) → ∀ x, x = A.zero) :=
  have h : ∀ x, A.mul x A.zero = A.zero := fun x =>
    A.cancel (A.mul x A.zero) _ _ ((A.mul_add x A.zero A.zero).symm.trans
      ((congrArg (A.mul x) (A.add_zero A.zero)).trans (A.add_zero _).symm))
  ⟨h,
   fun w _ => ⟨fun e => A.cancel w _ _ (e.trans (A.add_zero w).symm), fun e => e ▸ A.add_zero w⟩,
   fun ⟨w, hw⟩ x => (A.mul_one x).symm.trans
     ((congrArg (A.mul x) (hw.symm.trans (h w))).trans (h x))⟩

/-- `0` and `1` are each fixed by how they act, and `x + x = x ↔ x = 0`. -/
theorem zero_and_one_identified {R : Type u} (S : AddCancelSemiring R) :
    (∀ z, (∀ a, S.add a z = a) ↔ z = S.zero) ∧
    (∀ u, (∀ a, S.mul u a = a) ↔ u = S.one) ∧
    (∀ m, (∀ x y, S.mul m x = S.mul m y) ↔ m = S.zero) ∧
    (∀ x, S.add x x = x ↔ x = S.zero) :=
  ⟨fun z => ⟨fun h => (no_change_iff_zero S S.zero z).mp (h S.zero), fun h => h ▸ S.add_zero⟩,
   fun u => ⟨fun h => (S.mul_one u).symm.trans (h S.one), fun h => h ▸ S.one_mul⟩,
   fun m => ⟨fun h => (S.mul_one m).symm.trans ((h S.one S.zero).trans (mul_zero_forced S m)),
     fun h x y => h ▸ (zero_mul_forced S x).trans (zero_mul_forced S y).symm⟩,
   fun x => no_change_iff_zero S x x⟩

/-- `x * x = x` iff `x` is `0` or `1`. -/
theorem square_equal_iff {R : Type u} (D : SignedDomain R) (x : R) :
    D.mul x x = x ↔ x = D.zero ∨ x = D.one :=
  ⟨zero_or_one_of_mul_self D, fun h =>
    h.elim (fun e => e ▸ D.toSignedRing.zero_mul_forced _) (fun e => e ▸ D.one_mul _)⟩

/-- `1 = 0` iff every equation between numbers is true. -/
theorem one_eq_zero_iff_every_equation {R : Type u} (S : AddCancelSemiring R) :
    S.one = S.zero ↔ ∀ x y : R, x = y :=
  ⟨fun h x y =>
     have z : ∀ x, x = S.zero := fun x =>
       (S.mul_one x).symm.trans ((congrArg (S.mul x) h).trans (mul_zero_forced S x))
     (z x).trans (z y).symm,
   fun h => h _ _⟩

/-- `0 * c = a` never has exactly one solution iff `1 ≠ 0`. -/
theorem division_by_zero_iff {R : Type u} (S : AddCancelSemiring R) :
    (∀ a, ¬ ExactlyOne (fun c => S.mul S.zero c = a)) ↔ S.one ≠ S.zero := by
  constructor
  · intro h h10
    exact h S.zero ⟨S.zero, zero_mul_forced S S.zero,
      fun y _ => (one_eq_zero_iff_every_equation S).mp h10 y S.zero⟩
  · intro h10 a ⟨c, hc, hu⟩
    have h : ∀ x, S.mul S.zero x = a := fun x =>
      (zero_mul_forced S x).trans ((zero_mul_forced S c).symm.trans hc)
    exact h10 ((hu S.one (h _)).trans (hu S.zero (h _)).symm)

/-- Statements equivalent to `1 ≠ 0`. -/
theorem one_ne_zero_equivalents {R : Type u} (A : AssocSemiring R) :
    (A.add A.one A.one ≠ A.one ↔ A.one ≠ A.zero) ∧
    ((∀ w, A.add w A.one ≠ w) ↔ A.one ≠ A.zero) ∧
    ((∀ w, A.mul A.zero w ≠ A.one) ↔ A.one ≠ A.zero) ∧
    ((∀ a, ¬ ExactlyOne (fun c => A.mul A.zero c = a)) ↔ A.one ≠ A.zero) ∧
    ((∀ b r, A.mul r b = A.one → ∀ k, AssocSemiring.powR A r k ≠ A.zero) ↔ A.one ≠ A.zero) :=
  match AssocSemiring.nonnegative_seven_way_lock A with
  | ⟨h₁, _, _, h₄, h₅, h₆⟩ => ⟨h₁, h₄, h₅, division_by_zero_iff A.toAddCancelSemiring, h₆⟩

/-! ## 5. Existence and Arithmetic -/

/-- `P` has exactly `n` members: they are listed by `g` without repetition. -/
def HasCount {V : Type v} (n : Nat) (P : V → Prop) : Prop :=
  ∃ g : Fin n → V, (∀ i j, g i = g j → i = j) ∧ ∀ y, P y ↔ ∃ i, g i = y

private theorem fin_one : ∀ i : Fin 1, i = ⟨0, Nat.zero_lt_succ 0⟩
  | ⟨0, _⟩     => rfl
  | ⟨n + 1, h⟩ => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero n)

private theorem fin_zero (i : Fin 0) : False := Nat.not_lt_zero i.val i.isLt

theorem count_one_iff {V : Type v} (P : V → Prop) : HasCount 1 P ↔ ExactlyOne P :=
  ⟨fun ⟨g, _, h⟩ => ⟨g ⟨0, Nat.zero_lt_succ 0⟩, (h _).mpr ⟨_, rfl⟩, fun y hy =>
     match (h y).mp hy with
     | ⟨i, e⟩ => e.symm.trans (congrArg g (fin_one i))⟩,
   fun ⟨a, ha, hu⟩ => ⟨fun _ => a, fun i j _ => (fin_one i).trans (fin_one j).symm,
     fun y => ⟨fun hy => ⟨⟨0, Nat.zero_lt_succ 0⟩, (hu y hy).symm⟩, fun ⟨_, e⟩ => e ▸ ha⟩⟩⟩

theorem count_zero_iff {V : Type v} (P : V → Prop) : HasCount 0 P ↔ ∀ y, ¬ P y :=
  ⟨fun ⟨_, _, h⟩ y hy => match (h y).mp hy with | ⟨i, _⟩ => fin_zero i,
   fun h => ⟨fun i => (fin_zero i).elim, fun i => (fin_zero i).elim,
     fun y => ⟨fun hy => absurd hy (h y), fun ⟨i, _⟩ => (fin_zero i).elim⟩⟩⟩

private theorem two_of_count {V : Type v} (P : V → Prop) (n : Nat) (h : HasCount (n + 2) P) :
    ∃ x y, P x ∧ P y ∧ x ≠ y :=
  match h with
  | ⟨g, hinj, hm⟩ =>
    ⟨g ⟨0, Nat.zero_lt_succ _⟩, g ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩,
     (hm _).mpr ⟨_, rfl⟩, (hm _).mpr ⟨_, rfl⟩,
     fun e => Nat.noConfusion (congrArg Fin.val (hinj _ _ e))⟩

/-- The number of common descriptions is `1` when something occurs and `0` otherwise. -/
theorem description_count {U : Type u} {V : Type v} (z : V) (H : U → Prop) (n : Nat) :
    HasCount n (Described (fun _ : U => z) H) ↔ (n = 1 ∧ Occurs H) ∨ (n = 0 ∧ ¬ Occurs H) := by
  constructor
  · intro h
    match n, h with
    | 0, h => exact Or.inr ⟨rfl, fun ⟨x, hx⟩ => (count_zero_iff _).mp h z ⟨x, hx, rfl⟩⟩
    | 1, h =>
      exact Or.inl ⟨rfl, match (count_one_iff _).mp h with | ⟨_, ⟨x, hx, _⟩, _⟩ => ⟨x, hx⟩⟩
    | n + 2, h =>
      exact match two_of_count _ n h with
        | ⟨_, _, ⟨_, _, e⟩, ⟨_, _, e'⟩, hne⟩ => absurd (e.symm.trans e') hne
  · intro h
    match h with
    | Or.inl ⟨e, ho⟩ => subst e; exact (count_one_iff _).mpr ((common_description z H).1 ho)
    | Or.inr ⟨e, ho⟩ => subst e; exact (count_zero_iff _).mpr ((common_description z H).2 ho)

/-- Pairs of one occurrence from `H` and one from `K`. -/
def Both {U : Type u} {W : Type w} (H : U → Prop) (K : W → Prop) : U × W → Prop :=
  fun p => H p.1 ∧ K p.2

/-- The count for "both" is the product of the counts. -/
theorem both_count_is_product {U : Type u} {W : Type w} {V : Type v} (z : V) (H : U → Prop)
    (K : W → Prop) (a b : Nat) (ha : HasCount a (Described (fun _ : U => z) H))
    (hb : HasCount b (Described (fun _ : W => z) K)) :
    HasCount (a * b) (Described (fun _ : U × W => z) (Both H K)) := by
  have both : Occurs (Both H K) ↔ Occurs H ∧ Occurs K :=
    ⟨fun ⟨(x, y), hx, hy⟩ => ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨(x, y), hx, hy⟩⟩
  refine (description_count z (Both H K) (a * b)).mpr ?_
  match (description_count z H a).mp ha, (description_count z K b).mp hb with
  | Or.inl ⟨e, h⟩, Or.inl ⟨e', h'⟩ => subst e; subst e'; exact Or.inl ⟨rfl, both.mpr ⟨h, h'⟩⟩
  | Or.inl ⟨e, _⟩, Or.inr ⟨e', h'⟩ =>
    subst e; subst e'; exact Or.inr ⟨rfl, fun o => h' (both.mp o).2⟩
  | Or.inr ⟨e, h⟩, Or.inl ⟨e', _⟩ =>
    subst e; subst e'; exact Or.inr ⟨rfl, fun o => h (both.mp o).1⟩
  | Or.inr ⟨e, h⟩, Or.inr ⟨e', _⟩ =>
    subst e; subst e'; exact Or.inr ⟨rfl, fun o => h (both.mp o).1⟩

/-- The correspondence between existence and arithmetic. -/
theorem existence_arithmetic {U : Type u} {W : Type w} {V : Type v} {R : Type u} (z : V)
    (H : U → Prop) (K : W → Prop) (D : SignedDomain R) :
    (∀ n, HasCount n (Described (fun _ : U => z) H) ↔
      (n = 1 ∧ Occurs H) ∨ (n = 0 ∧ ¬ Occurs H)) ∧
    ((Occurs H → ∀ Q : V → Prop,
        (SomeHas (Described (fun _ : U => z) H) Q ↔ EveryHas (Described (fun _ : U => z) H) Q)) ∧
     (¬ Occurs H → ∀ Q : V → Prop,
        ¬ (SomeHas (Described (fun _ : U => z) H) Q ↔
            EveryHas (Described (fun _ : U => z) H) Q))) ∧
    (∀ a b, HasCount a (Described (fun _ : U => z) H) → HasCount b (Described (fun _ : W => z) K) →
      HasCount (a * b) (Described (fun _ : U × W => z) (Both H K))) ∧
    (∀ f : Bool → R, (∀ p q, f (p && q) = D.mul (f p) (f q)) → f true ≠ f false →
      f true = D.one ∧ f false = D.zero) ∧
    ((∃ f : Bool → R, (∀ p q, f (p && q) = D.mul (f p) (f q)) ∧ f true ≠ f false) ↔
      D.one ≠ D.zero) :=
  ⟨description_count z H,
   ⟨fun h => (exactly_one_iff_never_differ _).mp ((common_description z H).1 h),
    fun h => (none_iff_always_differ _).mp ((common_description z H).2 h)⟩,
   both_count_is_product z H K, presence_one_absence_zero D, correspondence_iff_one_ne_zero D⟩

/-- If "both present" is addition, presence and absence are both `0`. -/
theorem addition_gives_both_zero {R : Type u} (S : AddCancelSemiring R) (f : Bool → R)
    (hf : ∀ p q : Bool, f (p && q) = S.add (f p) (f q)) : f true = S.zero ∧ f false = S.zero :=
  ⟨(no_change_iff_zero S _ _).mp (hf true true).symm,
   (no_change_iff_zero S _ _).mp (hf false false).symm⟩

/-- When no two occurrences are distinguished, there is exactly one description iff something
    occurs. -/
theorem no_distinction_one_iff {U : Type u} {V : Type v} (f : U → V) (H : U → Prop)
    (hf : ∀ x x', H x → H x' → f x = f x') : ExactlyOne (Described f H) ↔ Occurs H :=
  ⟨fun ⟨_, ⟨x, hx, _⟩, _⟩ => ⟨x, hx⟩,
   fun ⟨x, hx⟩ => ⟨f x, ⟨x, hx, rfl⟩, fun _ ⟨x', hx', e⟩ => e.symm.trans (hf x' x hx' hx)⟩⟩

/-- There are two different descriptions iff two occurrences are distinguished. -/
theorem two_descriptions_iff {U : Type u} {V : Type v} (f : U → V) (H : U → Prop) :
    (∃ y y', Described f H y ∧ Described f H y' ∧ y ≠ y') ↔
      ∃ x x', H x ∧ H x' ∧ f x ≠ f x' :=
  ⟨fun ⟨_, _, ⟨x, hx, e⟩, ⟨x', hx', e'⟩, h⟩ =>
     ⟨x, x', hx, hx', fun q => h (e.symm.trans (q.trans e'))⟩,
   fun ⟨x, x', hx, hx', h⟩ => ⟨f x, f x', ⟨x, hx, rfl⟩, ⟨x', hx', rfl⟩, h⟩⟩

/-- At `0` some equation has a solution and some equation has none, iff `1 ≠ 0`. -/
theorem solved_and_unsolved_iff {R : Type u} (S : AddCancelSemiring R) :
    ((∃ a c, S.mul S.zero c = a) ∧ ∃ a, ¬ ∃ c, S.mul S.zero c = a) ↔ S.one ≠ S.zero :=
  ⟨fun ⟨_, _, ha⟩ h => ha ⟨S.zero, (one_eq_zero_iff_every_equation S).mp h _ _⟩,
   fun h => ⟨⟨_, S.zero, rfl⟩, S.one, fun ⟨c, hc⟩ => h (hc.symm.trans (zero_mul_forced S c))⟩⟩

/-- Where every nonzero number has a reciprocal, `0` is the only multiplier with an equation
    that has no solution. -/
theorem unsolved_only_at_zero {R : Type u} (A : AssocSemiring R) (h10 : A.one ≠ A.zero)
    (hr : ∀ m, m ≠ A.zero → ∃ r, A.mul m r = A.one) (m : R) (hd : m = A.zero ∨ m ≠ A.zero) :
    (∃ a, ¬ ∃ c, A.mul m c = a) ↔ m = A.zero := by
  constructor
  · intro ⟨a, ha⟩
    exact hd.resolve_right fun hm => match hr m hm with
      | ⟨r, e⟩ => ha ⟨A.mul r a, by rw [← A.mul_assoc, e, A.one_mul]⟩
  · intro h
    exact ⟨A.one, fun ⟨c, hc⟩ =>
      h10 (hc.symm.trans (h ▸ zero_mul_forced A.toAddCancelSemiring c))⟩

/-! ## 6. No Number Is Infinity -/

/-- Where every member has a greater one, no member is greatest. -/
theorem no_greatest {X : Type u} (lt : X → X → Prop) (irr : ∀ x, ¬ lt x x)
    (tr : ∀ x y z, lt x y → lt y z → lt x z) (gr : ∀ x, ∃ y, lt x y) :
    ¬ ∃ m, ∀ x, x = m ∨ lt x m :=
  fun ⟨m, h⟩ => match gr m with
    | ⟨y, hy⟩ => (h y).elim (fun e => irr m (e ▸ hy)) (fun l => irr m (tr m y m hy l))

/-- No member is greater than every member. -/
theorem none_greater_than_all {X : Type u} (lt : X → X → Prop) (irr : ∀ x, ¬ lt x x) :
    ¬ ∃ m, ∀ x, lt x m :=
  fun ⟨m, h⟩ => irr m (h m)

/-- Every counting number is exceeded, and none exceeds them all. -/
theorem counts_have_limits :
    (∀ n : PosNat, ∃ b, PosNat.PosLt n b) ∧ ¬ ∃ b, ∀ n : PosNat, PosNat.PosLt n b :=
  ⟨fun n => ⟨PosNat.succ n, PosNat.PosLt.base⟩, no_single_limit_for_all⟩

/-- If every unending list has a total from which a first term can be taken, every number
    is `0`. -/
theorem no_total_for_all_lists {R : Type u} (S : AddCancelSemiring R) (T : (Nat → R) → R)
    (h : ∀ x : Nat → R, T x = S.add (x 0) (T (fun n => x (n + 1)))) : ∀ a, a = S.zero :=
  endless_equal_terms_total S T h

/-! ## 7. The Endless Line -/

/-- A line: joined by steps, with no end, and never returning. -/
structure Line (X : Type u) where
  next         : X → X
  prev         : X → X
  noEnd        : NoEnd next prev
  joined       : Joined next
  neverReturns : NeverReturns next

/-- On an unmarked line any point can take the place of any other, and no property of the line
    separates them. -/
theorem line_unmarked {X : Type u} (L : Line X) :
    (∀ x y, ∃ f, Rearrangement L.next f ∧ f x = y) ∧
    ∀ Q : X → Prop, OfTheLine L.next Q → (∃ x, Q x) → ∀ x, Q x :=
  ⟨points_interchange L.noEnd L.joined, unmarked_point_not_identified L.noEnd L.joined⟩

/-- From a mark `o` there is exactly one numbering, and each point has exactly one number. -/
theorem line_numbering {X : Type u} (L : Line X) (o : X) :
    ∃ g : Int → X, (g 0 = o ∧ ∀ n, g (n + 1) = L.next (g n)) ∧
      (∀ x, ∃ n, g n = x) ∧ (∀ m n, g m = g n → m = n) ∧
      ∀ g' : Int → X, g' 0 = o → (∀ n, g' (n + 1) = L.next (g' n)) → ∀ n, g' n = g n :=
  ⟨number L.next L.prev o, ⟨rfl, number_step L.noEnd.2 o⟩, number_onto L.noEnd.1 L.joined o,
   number_once L.noEnd L.neverReturns o,
   fun g' h0 hs => numbering_forced L.noEnd.1 o g' hs h0⟩

/-- Two adjacent marks leave every point in place. -/
theorem line_two_marks {X : Type u} (L : Line X) (o : X) (f : X → X)
    (hf : (∀ x, f (L.next x) = L.next (f x)) ∨ ∀ x, f (L.next x) = L.prev (f x))
    (h0 : f o = o) (h1 : f (L.next o) = L.next o) : ∀ x, f x = x :=
  zero_and_one_fix_all L.noEnd L.joined L.neverReturns o f hf h0 h1

/-- Splitting every step in two gives a line. -/
def lineHalved {X : Type u} (L : Line X) : Line (X × Bool) :=
  have h := halved_line_is_such_a_line L.noEnd L.joined L.neverReturns
  ⟨halfStep L.next, halfBack L.prev, h.1, h.2.1, h.2.2⟩

end InvariantMechanics.MainResults

#print axioms InvariantMechanics.MainResults.nothing_and_infinity
#print axioms InvariantMechanics.MainResults.no_thing_is_nothing_or_infinity
#print axioms InvariantMechanics.MainResults.no_last_member_excludes
#print axioms InvariantMechanics.MainResults.absolute_invariance
#print axioms InvariantMechanics.MainResults.common_description
#print axioms InvariantMechanics.MainResults.singular_distinction
#print axioms InvariantMechanics.MainResults.four_rules
#print axioms InvariantMechanics.MainResults.zero_and_one_identified
#print axioms InvariantMechanics.MainResults.square_equal_iff
#print axioms InvariantMechanics.MainResults.one_eq_zero_iff_every_equation
#print axioms InvariantMechanics.MainResults.division_by_zero_iff
#print axioms InvariantMechanics.MainResults.one_ne_zero_equivalents
#print axioms InvariantMechanics.MainResults.description_count
#print axioms InvariantMechanics.MainResults.both_count_is_product
#print axioms InvariantMechanics.MainResults.existence_arithmetic
#print axioms InvariantMechanics.MainResults.addition_gives_both_zero
#print axioms InvariantMechanics.MainResults.no_distinction_one_iff
#print axioms InvariantMechanics.MainResults.two_descriptions_iff
#print axioms InvariantMechanics.MainResults.solved_and_unsolved_iff
#print axioms InvariantMechanics.MainResults.unsolved_only_at_zero
#print axioms InvariantMechanics.MainResults.no_greatest
#print axioms InvariantMechanics.MainResults.none_greater_than_all
#print axioms InvariantMechanics.MainResults.counts_have_limits
#print axioms InvariantMechanics.MainResults.no_total_for_all_lists
#print axioms InvariantMechanics.MainResults.line_unmarked
#print axioms InvariantMechanics.MainResults.line_numbering
#print axioms InvariantMechanics.MainResults.line_two_marks
#print axioms InvariantMechanics.MainResults.lineHalved
