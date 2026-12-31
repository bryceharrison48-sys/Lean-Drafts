import Proofs.InvariantCorrespondence

/-!
# Occurrence, Displacement, and Elapsed Time

- `shared_present_gives_each`, `each_present_not_shared`, `inherent_present`: a present for
  every occurrence and one present shared by all are different claims.
- `equal_treatment_is_occurrence_count`, `next_occurrence`: an additive measure that treats
  opposing unit movements equally is `c * (P + N)`, and each occurrence adds one.
- `same_displacement_iff`, `opposing_pairs_add_occurrences`: equal displacement means the
  movements differ by opposing pairs, each adding two occurrences.
- `geometric_identity`, `geometric_two_stages`, `powerSum_one`: at `1` the identity
  `(a - 1) * S n = a ^ n - 1` reads `0 * n = 0`.
- `no_elapsed_time_from_positions`, `position_measure_is_displacement`: positions alone give
  displacement and never a nonzero elapsed quantity.
- `start_survives_twice`, `step_recovered`: opposing progressions sum to twice the start.
- `repetition_changes_nothing_iff`, `identity_stays_occurrence_advances`: `0` and `1` are the
  multipliers unchanged by repetition; `1 * 1 = 1` while `1 + 1 ≠ 1`.
-/

universe u v

namespace InvariantMechanics.OccurrenceAndTime

open AddCancelSemiring

/-! ## 1. The Present -/

/-- One present shared by every occurrence gives each occurrence a present. -/
theorem shared_present_gives_each {E : Type u} {T : Type v} (P : E → T → Prop) :
    (∃ p : T, ∀ e : E, P e p) → ∀ e : E, ∃ p : T, P e p :=
  fun ⟨p, h⟩ e => ⟨p, h e⟩

/-- Each occurrence can have a present with none shared by all. -/
theorem each_present_not_shared :
    ∃ P : Bool → Bool → Prop, (∀ e, ∃ p, P e p) ∧ ¬ ∃ p, ∀ e, P e p :=
  ⟨fun e p => p = e, fun e => ⟨e, rfl⟩, fun ⟨_, h⟩ => nomatch (h true).symm.trans (h false)⟩

/-- When the present is the occurrence itself, each has one, and one is shared by all iff
    there is exactly one occurrence. -/
theorem inherent_present {E : Type u} :
    (∀ e : E, ∃ p : E, p = e) ∧ ((∃ p : E, ∀ e : E, p = e) ↔ ∃ x : E, ∀ y : E, y = x) :=
  ⟨fun e => ⟨e, rfl⟩,
   ⟨fun ⟨p, h⟩ => ⟨p, fun y => (h y).symm⟩, fun ⟨x, h⟩ => ⟨x, fun e => (h e).symm⟩⟩⟩

/-! ## 2. Occurrence Count -/

/-- The sum of `n` ones. -/
def units {R : Type u} (S : AddCancelSemiring R) : Nat → R
  | 0     => S.zero
  | n + 1 => S.add (units S n) S.one

theorem units_add {R : Type u} (S : AddCancelSemiring R) (m : Nat) :
    ∀ n : Nat, units S (m + n) = S.add (units S m) (units S n)
  | 0     => (S.add_zero _).symm
  | n + 1 => (congrArg (fun z => S.add z S.one) (units_add S m n)).trans (S.add_assoc _ _ _)

/-- An additive measure of positive and negative unit movements is fixed by its value on each. -/
theorem additive_measure {R : Type u} (S : AddCancelSemiring R) (T : Nat → Nat → R)
    (hadd : ∀ P N P' N' : Nat, T (P + P') (N + N') = S.add (T P N) (T P' N')) (P N : Nat) :
    T P N = S.add (S.mul (T 1 0) (units S P)) (S.mul (T 0 1) (units S N)) := by
  have h00 : T 0 0 = S.zero := (no_change_iff_zero S (T 0 0) (T 0 0)).mp (hadd 0 0 0 0).symm
  have hP : ∀ P, T P 0 = S.mul (T 1 0) (units S P) := by
    intro P
    induction P with
    | zero => exact h00.trans (mul_zero_forced S _).symm
    | succ P ih =>
      change T (P + 1) (0 + 0) = S.mul (T 1 0) (S.add (units S P) S.one)
      rw [hadd, ih, S.left_distrib, S.mul_one]
  have hN : ∀ N, T 0 N = S.mul (T 0 1) (units S N) := by
    intro N
    induction N with
    | zero => exact h00.trans (mul_zero_forced S _).symm
    | succ N ih =>
      change T (0 + 0) (N + 1) = S.mul (T 0 1) (S.add (units S N) S.one)
      rw [hadd, ih, S.left_distrib, S.mul_one]
  have h := hadd P 0 0 N
  rw [hP, hN, Nat.zero_add N] at h
  exact h

/-- An additive measure giving opposing unit movements the same value is `c * (P + N)`. -/
theorem equal_treatment_is_occurrence_count {R : Type u} (S : AddCancelSemiring R)
    (T : Nat → Nat → R)
    (hadd : ∀ P N P' N' : Nat, T (P + P') (N + N') = S.add (T P N) (T P' N'))
    (heq : T 1 0 = T 0 1) (P N : Nat) : T P N = S.mul (T 1 0) (units S (P + N)) := by
  rw [additive_measure S T hadd, units_add, S.left_distrib, heq]

/-- Either movement adds one occurrence; the new count is not `0` and not the old count. -/
theorem next_occurrence (P N : Nat) :
    (P + 1) + N = (P + N) + 1 ∧ P + (N + 1) = (P + N) + 1 ∧
    (P + N) + 1 ≠ 0 ∧ (P + N) + 1 ≠ P + N :=
  ⟨Nat.succ_add P N, rfl, (fun h => nomatch h), Nat.succ_ne_self (P + N)⟩

/-! ## 3. Displacement -/

private theorem nat_add_left_cancel : ∀ (k : Nat) {a b : Nat}, k + a = k + b → a = b
  | 0,     a, b, h => (Nat.zero_add a).symm.trans (h.trans (Nat.zero_add b))
  | k + 1, a, b, h =>
      nat_add_left_cancel k (Nat.succ.inj ((Nat.succ_add k a).symm.trans
        (h.trans (Nat.succ_add k b))))

private theorem nat_compare : ∀ P Q : Nat, (∃ k, Q = P + k) ∨ (∃ k, P = Q + k)
  | 0,     Q     => Or.inl ⟨Q, (Nat.zero_add Q).symm⟩
  | P + 1, 0     => Or.inr ⟨P + 1, (Nat.zero_add _).symm⟩
  | P + 1, Q + 1 => match nat_compare P Q with
    | Or.inl ⟨k, h⟩ => Or.inl ⟨k, (congrArg Nat.succ h).trans (Nat.succ_add P k).symm⟩
    | Or.inr ⟨k, h⟩ => Or.inr ⟨k, (congrArg Nat.succ h).trans (Nat.succ_add Q k).symm⟩

/-- Displacements agree (`P - N = P' - N'`, written without subtraction) iff the movements
    differ by opposing pairs. -/
theorem same_displacement_iff (P N P' N' : Nat) :
    P + N' = P' + N ↔
      ∃ k : Nat, (P' = P + k ∧ N' = N + k) ∨ (P = P' + k ∧ N = N' + k) := by
  constructor
  · intro h
    match nat_compare P P' with
    | Or.inl ⟨k, hk⟩ =>
      rw [hk, Nat.add_assoc] at h
      exact ⟨k, Or.inl ⟨hk, (nat_add_left_cancel P h).trans (Nat.add_comm k N)⟩⟩
    | Or.inr ⟨k, hk⟩ =>
      rw [hk, Nat.add_assoc] at h
      exact ⟨k, Or.inr ⟨hk, (nat_add_left_cancel P' h).symm.trans (Nat.add_comm k N')⟩⟩
  · intro ⟨k, h⟩
    cases h with
    | inl h => rw [h.1, h.2, Nat.add_assoc, Nat.add_comm N k]
    | inr h => rw [h.1, h.2, Nat.add_assoc, Nat.add_comm N' k]

/-- `k` opposing pairs add `k + k` occurrences. -/
theorem opposing_pairs_add_occurrences (P N k : Nat) :
    (P + k) + (N + k) = (P + N) + (k + k) := by
  rw [Nat.add_assoc, ← Nat.add_assoc k N k, Nat.add_comm k N, Nat.add_assoc N k k,
    ← Nat.add_assoc]

/-! ## 4. Subtraction and the Count Hidden by Zero -/

theorem neg_one_mul {R : Type u} (G : SignedRing R) (x : R) :
    G.mul (G.neg G.one) x = G.neg x := by
  apply G.add_left_cancel x
  have h := G.right_distrib G.one (G.neg G.one) x
  rw [G.add_neg, G.one_mul, G.zero_mul_forced] at h
  exact h.symm.trans (G.add_neg x).symm

/-- `a ^ n`. -/
def power {R : Type u} (G : SignedRing R) (a : R) : Nat → R
  | 0     => G.one
  | n + 1 => G.mul a (power G a n)

/-- `S n = 1 + a + ⋯ + a ^ (n - 1)`. -/
def powerSum {R : Type u} (G : SignedRing R) (a : R) : Nat → R
  | 0     => G.zero
  | n + 1 => G.add (powerSum G a n) (power G a n)

private theorem geometric_aux {R : Type u} (G : SignedRing R) (a : R) :
    ∀ n : Nat, G.add (G.mul (G.sub a G.one) (powerSum G a n)) G.one = power G a n
  | 0 => by
      change G.add (G.mul _ G.zero) G.one = G.one
      rw [G.mul_zero_forced, G.zero_add]
  | n + 1 => by
      change G.add (G.mul (G.sub a G.one) (G.add (powerSum G a n) (power G a n))) G.one =
        G.mul a (power G a n)
      rw [G.left_distrib, G.add_assoc, G.add_comm _ G.one, ← G.add_assoc, geometric_aux G a n]
      change G.add (power G a n) (G.mul (G.add a (G.neg G.one)) (power G a n)) = _
      rw [G.right_distrib, neg_one_mul, G.add_comm (G.mul a (power G a n)), ← G.add_assoc,
        G.add_neg, G.zero_add]

/-- `(a - 1) * S n = a ^ n - 1`. -/
theorem geometric_identity {R : Type u} (G : SignedRing R) (a : R) (n : Nat) :
    G.mul (G.sub a G.one) (powerSum G a n) = G.sub (power G a n) G.one := by
  rw [← geometric_aux G a n]
  change _ = G.add (G.add _ G.one) (G.neg G.one)
  rw [G.add_assoc, G.add_neg, G.add_zero]

/-- `(a - 1) * (S n - S m) = a ^ n - a ^ m`. -/
theorem geometric_two_stages {R : Type u} (G : SignedRing R) (a : R) (m n : Nat) :
    G.mul (G.sub a G.one) (G.sub (powerSum G a n) (powerSum G a m)) =
      G.sub (power G a n) (power G a m) := by
  change G.mul _ (G.add _ (G.neg _)) = _
  rw [G.left_distrib, G.mul_neg, geometric_identity, geometric_identity]
  change G.add (G.add _ (G.neg G.one)) (G.neg (G.add (power G a m) (G.neg G.one))) = G.add _ _
  have h : G.add (G.neg G.one) (G.add (G.neg (power G a m)) (G.neg (G.neg G.one))) =
      G.neg (power G a m) := by
    rw [G.add_comm (G.neg (power G a m)), ← G.add_assoc, G.add_neg, G.zero_add]
  rw [G.neg_add, G.add_assoc, h]

theorem power_one {R : Type u} (G : SignedRing R) : ∀ n : Nat, power G G.one n = G.one
  | 0     => rfl
  | n + 1 => (G.one_mul _).trans (power_one G n)

/-- At `a = 1` the sum `S n` is the count `n`. -/
theorem powerSum_one {R : Type u} (G : SignedRing R) :
    ∀ n : Nat, powerSum G G.one n = units G.toAddCancelSemiring n
  | 0     => rfl
  | n + 1 => by
      change G.add (powerSum G G.one n) (power G G.one n) =
        G.add (units G.toAddCancelSemiring n) G.one
      rw [powerSum_one G n, power_one]

/-! ## 5. Elapsed Time and Position -/

/-- A nonnegative additive quantity determined by start and end positions alone is `0`. -/
theorem no_elapsed_time_from_positions {X : Type u} {V : Type v} (add : V → V → V) (zero : V)
    (Nonneg : V → Prop) (add_zero : ∀ a, add a zero = a)
    (cancel : ∀ a b c, add a b = add a c → b = c)
    (zero_of_sum : ∀ a b, Nonneg a → Nonneg b → add a b = zero → a = zero)
    (T : X → X → V) (nonneg : ∀ x y, Nonneg (T x y))
    (additive : ∀ x y z, add (T x y) (T y z) = T x z) (x y : X) : T x y = zero :=
  have h0 : T x x = zero := cancel (T x x) _ _ ((additive x x x).trans (add_zero _).symm)
  zero_of_sum _ _ (nonneg x y) (nonneg y x) ((additive x y x).trans h0)

/-- An additive quantity determined by positions alone is a difference of positions. -/
theorem position_measure_is_displacement {X : Type v} {R : Type u} (G : SignedRing R)
    (T : X → X → R) (additive : ∀ x y z, G.add (T x y) (T y z) = T x z) (o x y : X) :
    T x y = G.sub (T o y) (T o x) := by
  rw [← additive o x y]
  change _ = G.add (G.add _ _) (G.neg _)
  rw [G.add_comm (T o x), G.add_assoc, G.add_neg, G.add_zero]

/-! ## 6. Opposing Progressions -/

/-- `s + q 0 + ⋯ + q (n - 1)`. -/
def ascending {R : Type u} (G : SignedRing R) (s : R) (q : Nat → R) : Nat → R
  | 0     => s
  | n + 1 => G.add (ascending G s q n) (q n)

/-- `s - q 0 - ⋯ - q (n - 1)`. -/
def descending {R : Type u} (G : SignedRing R) (s : R) (q : Nat → R) : Nat → R
  | 0     => s
  | n + 1 => G.add (descending G s q n) (G.neg (q n))

/-- Opposing progressions from `s` sum to `s + s`. -/
theorem start_survives_twice {R : Type u} (G : SignedRing R) (s : R) (q : Nat → R) :
    ∀ n : Nat, G.add (ascending G s q n) (descending G s q n) = G.add s s
  | 0     => rfl
  | n + 1 => by
      change G.add (G.add _ (q n)) (G.add _ (G.neg (q n))) = _
      rw [G.add_assoc, G.add_comm (q n), G.add_assoc, G.add_comm (G.neg (q n)), G.add_neg,
        G.add_zero]
      exact start_survives_twice G s q n

/-- Subtracting successive results recovers the quantity introduced at that stage. -/
theorem step_recovered {R : Type u} (G : SignedRing R) (s : R) (q : Nat → R) (n : Nat) :
    G.sub (ascending G s q (n + 1)) (ascending G s q n) = q n := by
  change G.add (G.add _ (q n)) (G.neg _) = _
  rw [G.add_comm _ (q n), G.add_assoc, G.add_neg, G.add_zero]

/-! ## 7. Zero and One Under Repetition -/

/-- Repeating a multiplication changes nothing iff the multiplier is `0` or `1`. -/
theorem repetition_changes_nothing_iff {R : Type u} (D : SignedDomain R) (m : R) :
    (∀ x : R, D.mul m (D.mul m x) = D.mul m x) ↔ m = D.zero ∨ m = D.one := by
  constructor
  · intro h
    have h1 := h D.one
    rw [D.mul_one] at h1
    have hz : D.mul m (D.toSignedRing.sub m D.one) = D.zero := by
      change D.mul m (D.add m (D.neg D.one)) = D.zero
      rw [D.left_distrib, h1, D.toSignedRing.mul_neg, D.mul_one]
      exact D.add_neg m
    exact (D.no_zero_divisors _ _ hz).imp id (D.toSignedRing.sub_eq_zero_iff m D.one).mp
  · intro h x
    cases h with
    | inl h => rw [h, D.toSignedRing.zero_mul_forced x, D.toSignedRing.zero_mul_forced]
    | inr h => rw [h, D.one_mul, D.one_mul]

/-- `1 * 1 = 1` while, when `1 ≠ 0`, `1 + 1 ≠ 1`. -/
theorem identity_stays_occurrence_advances {R : Type u} (S : AddCancelSemiring R)
    (h10 : S.one ≠ S.zero) : S.mul S.one S.one = S.one ∧ S.add S.one S.one ≠ S.one :=
  ⟨S.one_mul S.one, fun h => h10 ((no_change_iff_zero S S.one S.one).mp h)⟩

end InvariantMechanics.OccurrenceAndTime

#print axioms InvariantMechanics.OccurrenceAndTime.shared_present_gives_each
#print axioms InvariantMechanics.OccurrenceAndTime.each_present_not_shared
#print axioms InvariantMechanics.OccurrenceAndTime.inherent_present
#print axioms InvariantMechanics.OccurrenceAndTime.additive_measure
#print axioms InvariantMechanics.OccurrenceAndTime.equal_treatment_is_occurrence_count
#print axioms InvariantMechanics.OccurrenceAndTime.next_occurrence
#print axioms InvariantMechanics.OccurrenceAndTime.same_displacement_iff
#print axioms InvariantMechanics.OccurrenceAndTime.opposing_pairs_add_occurrences
#print axioms InvariantMechanics.OccurrenceAndTime.geometric_identity
#print axioms InvariantMechanics.OccurrenceAndTime.geometric_two_stages
#print axioms InvariantMechanics.OccurrenceAndTime.powerSum_one
#print axioms InvariantMechanics.OccurrenceAndTime.no_elapsed_time_from_positions
#print axioms InvariantMechanics.OccurrenceAndTime.position_measure_is_displacement
#print axioms InvariantMechanics.OccurrenceAndTime.start_survives_twice
#print axioms InvariantMechanics.OccurrenceAndTime.step_recovered
#print axioms InvariantMechanics.OccurrenceAndTime.repetition_changes_nothing_iff
#print axioms InvariantMechanics.OccurrenceAndTime.identity_stays_occurrence_advances
