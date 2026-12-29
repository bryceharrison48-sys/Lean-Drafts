/-!
# 1D — One-Dimensional Structure, Relational Coordinates, and Exact Obstructions (Bare Lean 4 Core)
Zero imports · Zero `sorry` · Zero custom axioms · Zero classical axioms.
-/

universe u v w

namespace OneDim

/-! ## 1. Minimal 1D Scalar Structure (`Scalar1D`) & Escaping 0D -/

/-- Minimal commutative scalar domain with distinct `0` and `1` (models a 1D coordinate line). -/
structure Scalar1D (R : Type u) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  add_assoc   : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm    : ∀ a b, add a b = add b a
  add_zero    : ∀ a, add a zero = a
  add_neg     : ∀ a, add a (neg a) = zero
  mul_assoc   : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm    : ∀ a b, mul a b = mul b a
  one_mul     : ∀ a, mul one a = a
  mul_one     : ∀ a, mul a one = a
  distrib_l   : ∀ x a b, mul x (add a b) = add (mul x a) (mul x b)
  distrib_r   : ∀ a b x, mul (add a b) x = add (mul a x) (mul b x)
  no_zero_div : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  one_ne_zero : one ≠ zero

namespace Scalar1D

def sub {R : Type u} (S : Scalar1D R) (a b : R) : R :=
  S.add a (S.neg b)

theorem zero_add {R : Type u} (S : Scalar1D R) (a : R) : S.add S.zero a = a :=
  Eq.trans (S.add_comm S.zero a) (S.add_zero a)

theorem neg_add {R : Type u} (S : Scalar1D R) (a : R) : S.add (S.neg a) a = S.zero :=
  Eq.trans (S.add_comm (S.neg a) a) (S.add_neg a)

theorem add_left_cancel {R : Type u} (S : Scalar1D R) (a b c : R)
    (h : S.add a b = S.add a c) : b = c :=
  Eq.trans (Eq.symm (zero_add S b))
    (Eq.trans (congrArg (fun z => S.add z b) (Eq.symm (neg_add S a)))
      (Eq.trans (S.add_assoc (S.neg a) a b)
        (Eq.trans (congrArg (S.add (S.neg a)) h)
          (Eq.trans (Eq.symm (S.add_assoc (S.neg a) a c))
            (Eq.trans (congrArg (fun z => S.add z c) (neg_add S a))
              (zero_add S c))))))

theorem mul_zero {R : Type u} (S : Scalar1D R) (a : R) : S.mul a S.zero = S.zero :=
  add_left_cancel S (S.mul a S.zero) (S.mul a S.zero) S.zero
    (Eq.trans (Eq.symm (S.distrib_l a S.zero S.zero))
      (Eq.trans (congrArg (S.mul a) (S.add_zero S.zero))
        (Eq.symm (S.add_zero (S.mul a S.zero)))))

theorem zero_mul {R : Type u} (S : Scalar1D R) (a : R) : S.mul S.zero a = S.zero :=
  Eq.trans (S.mul_comm S.zero a) (mul_zero S a)

theorem neg_zero {R : Type u} (S : Scalar1D R) : S.neg S.zero = S.zero :=
  add_left_cancel S S.zero (S.neg S.zero) S.zero
    (Eq.trans (S.add_neg S.zero) (Eq.symm (S.add_zero S.zero)))

theorem sub_self {R : Type u} (S : Scalar1D R) (a : R) : sub S a a = S.zero :=
  S.add_neg a

theorem sub_eq_zero_iff {R : Type u} (S : Scalar1D R) (a b : R) :
    sub S a b = S.zero ↔ a = b :=
  ⟨fun h =>
     add_left_cancel S (S.neg b) a b
       (Eq.trans (S.add_comm (S.neg b) a)
         (Eq.trans h (Eq.trans (Eq.symm (S.add_neg b)) (S.add_comm b (S.neg b))))),
   fun h => Eq.trans (congrArg (fun z => sub S z b) h) (sub_self S b)⟩

theorem add_sub_cancel {R : Type u} (S : Scalar1D R) (o d : R) :
    sub S (S.add o d) o = d :=
  Eq.trans (S.add_comm (S.add o d) (S.neg o))
    (Eq.trans (Eq.symm (S.add_assoc (S.neg o) o d))
      (Eq.trans (congrArg (fun z => S.add z d) (neg_add S o)) (zero_add S d)))

theorem sub_add_cancel {R : Type u} (S : Scalar1D R) (o x : R) :
    S.add o (sub S x o) = x :=
  Eq.trans (S.add_comm o (S.add x (S.neg o)))
    (Eq.trans (S.add_assoc x (S.neg o) o)
      (Eq.trans (congrArg (S.add x) (neg_add S o)) (S.add_zero x)))

/-- A 1D scalar line escapes 0D collapse: `0` and `1` occupy distinct positions. -/
theorem oneD_escapes_zeroD {R : Type u} (S : Scalar1D R) :
    ¬ (∀ x y : R, x = y) :=
  fun h0 => S.one_ne_zero (h0 S.one S.zero)

/-- Finite sum of `k` zero-extent points stays `0` (stacking 0D points never creates positive span). -/
def sumZeros {R : Type u} (S : Scalar1D R) : Nat → R
  | 0     => S.zero
  | k + 1 => S.add (sumZeros S k) S.zero

theorem sumZeros_eq_zero {R : Type u} (S : Scalar1D R) :
    ∀ k : Nat, sumZeros S k = S.zero
  | 0     => rfl
  | k + 1 => Eq.trans (S.add_zero (sumZeros S k)) (sumZeros_eq_zero S k)

/-- Span comes from separation of two distinct positions (`a ≠ b ↔ b - a ≠ 0`). -/
theorem distinct_iff_nonzero_span {R : Type u} (S : Scalar1D R) (a b : R) :
    a ≠ b ↔ sub S b a ≠ S.zero :=
  ⟨fun hne h0 => hne (Eq.symm ((sub_eq_zero_iff S b a).mp h0)),
   fun hsp heq => hsp ((sub_eq_zero_iff S b a).mpr (Eq.symm heq))⟩

/-- One 1D Line, Two Independent Relational Coordinates:
    Three marked positions `(o, x, r)` on a 1D line yield the difference pair `(x - o, r - o)`,
    which uniquely recovers `(x, r)` from `o`; conversely, every pair `(A, B)` is realized on the line. -/
theorem three_points_two_relations {R : Type u} (S : Scalar1D R) (o : R) :
    (∀ x r : R, (S.add o (sub S x o), S.add o (sub S r o)) = (x, r)) ∧
    (∀ A B : R, (sub S (S.add o A) o, sub S (S.add o B) o) = (A, B)) :=
  ⟨fun x r =>
     Eq.trans (congrArg (fun z => (z, S.add o (sub S r o))) (sub_add_cancel S o x))
       (congrArg (fun z => (x, z)) (sub_add_cancel S o r)),
   fun A B =>
     Eq.trans (congrArg (fun z => (z, sub S (S.add o B) o)) (add_sub_cancel S o A))
       (congrArg (fun z => (A, z)) (add_sub_cancel S o B))⟩

/-- Symmetry breaking on `(1, 0)` vs. `(0, 1)`:
    `+` and `*` stay symmetric, while `-` splits into `+1 ≠ -1` (when `1 + 1 ≠ 0`)
    and `/` splits into `0` (`0 * 1 = 0`) vs. no solution (`∀ c, 0 * c ≠ 1`). -/
theorem symmetry_break_one_zero {R : Type u} (S : Scalar1D R)
    (h2 : S.add S.one S.one ≠ S.zero) :
    (S.add S.one S.zero = S.add S.zero S.one) ∧
    (S.mul S.one S.zero = S.mul S.zero S.one) ∧
    (sub S S.one S.zero ≠ sub S S.zero S.one) ∧
    (S.mul S.one S.zero = S.zero ∧ ∀ c, S.mul S.zero c ≠ S.one) :=
  have hsub1 : sub S S.one S.zero = S.one :=
    Eq.trans (congrArg (S.add S.one) (neg_zero S)) (S.add_zero S.one)
  have hsub2 : sub S S.zero S.one = S.neg S.one :=
    zero_add S (S.neg S.one)
  ⟨S.add_comm S.one S.zero,
   S.mul_comm S.one S.zero,
   fun heq =>
     have hpn : S.one = S.neg S.one :=
       Eq.trans (Eq.symm hsub1) (Eq.trans heq hsub2)
     h2 (Eq.trans (congrArg (S.add S.one) hpn) (S.add_neg S.one)),
   ⟨mul_zero S S.one,
    fun c hc => S.one_ne_zero (Eq.trans (Eq.symm hc) (zero_mul S c))⟩⟩

/-! ## 2. Exact 1D Linear Obstructions (Why Noncommuting Action & Singularities Force Dim ≥ 2) -/

/-- General 1D linear transformation `L_a(x) = a * x`. -/
def lin1D {R : Type u} (S : Scalar1D R) (a : R) : R → R :=
  fun x => S.mul a x

theorem lin1D_comp {R : Type u} (S : Scalar1D R) (a b x : R) :
    lin1D S a (lin1D S b x) = lin1D S (S.mul a b) x :=
  Eq.symm (S.mul_assoc a b x)

/-- Obstruction 1: Every two 1D linear transformations commute. -/
theorem lin1D_comm {R : Type u} (S : Scalar1D R) (a b x : R) :
    lin1D S a (lin1D S b x) = lin1D S b (lin1D S a x) :=
  Eq.trans (lin1D_comp S a b x)
    (Eq.trans (congrArg (fun z => S.mul z x) (S.mul_comm a b))
      (Eq.symm (lin1D_comp S b a x)))

/-- Obstruction 2: In 1D over a domain, the only square-zero nilpotent linear map is `0`. -/
theorem lin1D_no_nonzero_nilpotent {R : Type u} (S : Scalar1D R) (a : R)
    (hnil : ∀ x, lin1D S a (lin1D S a x) = S.zero) : a = S.zero :=
  have hsq : S.mul a a = S.zero :=
    Eq.trans (Eq.symm (S.mul_one (S.mul a a)))
      (Eq.trans (S.mul_assoc a a S.one) (hnil S.one))
  match S.no_zero_div a a hsq with
  | Or.inl h0 => h0
  | Or.inr h0 => h0

/-- Obstruction 3: The reciprocal singularity `N^2 = M^2 = 0, NM + MN = I` is impossible in 1D. -/
theorem lin1D_no_reciprocal_singularity {R : Type u} (S : Scalar1D R) :
    ¬ ∃ a b : R,
      (∀ x, lin1D S a (lin1D S a x) = S.zero) ∧
      (∀ x, lin1D S b (lin1D S b x) = S.zero) ∧
      (∀ x, S.add (lin1D S a (lin1D S b x)) (lin1D S b (lin1D S a x)) = x) :=
  fun ⟨a, b, ha, hb, hunit⟩ =>
    have ha0 : a = S.zero := lin1D_no_nonzero_nilpotent S a ha
    have hb0 : b = S.zero := lin1D_no_nonzero_nilpotent S b hb
    have h1 : S.add (S.mul a (S.mul b S.one)) (S.mul b (S.mul a S.one)) = S.one := hunit S.one
    have h0 : S.add (S.mul a (S.mul b S.one)) (S.mul b (S.mul a S.one)) = S.zero :=
      Eq.trans
        (congrArg (fun z => S.add z (S.mul b (S.mul a S.one)))
          (Eq.trans (congrArg (fun z => S.mul z (S.mul b S.one)) ha0) (zero_mul S (S.mul b S.one))))
        (Eq.trans (zero_add S (S.mul b (S.mul a S.one)))
          (Eq.trans (congrArg (fun z => S.mul z (S.mul a S.one)) hb0) (zero_mul S (S.mul a S.one))))
    S.one_ne_zero (Eq.trans (Eq.symm h1) h0)

/-- Obstruction 4: Any mutually absorbing pair of 1D linear maps (`EF = E, FE = F`) collapses to `E = F`. -/
theorem lin1D_mutually_absorbing_collapses {R : Type u} (S : Scalar1D R) (a b : R)
    (hef : ∀ x, lin1D S a (lin1D S b x) = lin1D S a x)
    (hfe : ∀ x, lin1D S b (lin1D S a x) = lin1D S b x) : a = b :=
  have hab : S.mul a b = a :=
    Eq.trans (Eq.symm (S.mul_one (S.mul a b)))
      (Eq.trans (S.mul_assoc a b S.one) (Eq.trans (hef S.one) (S.mul_one a)))
  have hba : S.mul b a = b :=
    Eq.trans (Eq.symm (S.mul_one (S.mul b a)))
      (Eq.trans (S.mul_assoc b a S.one) (Eq.trans (hfe S.one) (S.mul_one b)))
  Eq.trans (Eq.symm hab) (Eq.trans (S.mul_comm a b) hba)

/-- Obstruction 5 (Minimum Faithful Linear Action Dimension > 1):
    No system containing two noncommuting actions (`comp e f ≠ comp f e`) admits a faithful
    composition-preserving 1D linear realization. -/
theorem no_faithful_1D_linear_rep_of_noncommuting {R : Type u} {Act : Type v}
    (S : Scalar1D R) (comp : Act → Act → Act) (e f : Act) (hnc : comp e f ≠ comp f e) :
    ¬ ∃ rep : Act → R,
      (∀ u v, rep u = rep v → u = v) ∧
      (∀ u v x, lin1D S (rep (comp u v)) x = lin1D S (rep u) (lin1D S (rep v) x)) :=
  fun ⟨rep, hfaith, hhom⟩ =>
    have h1 : rep (comp e f) = S.mul (rep e) (rep f) :=
      Eq.trans (Eq.symm (S.mul_one (rep (comp e f))))
        (Eq.trans (hhom e f S.one)
          (Eq.trans (Eq.symm (S.mul_assoc (rep e) (rep f) S.one))
            (S.mul_one (S.mul (rep e) (rep f)))))
    have h2 : rep (comp f e) = S.mul (rep f) (rep e) :=
      Eq.trans (Eq.symm (S.mul_one (rep (comp f e))))
        (Eq.trans (hhom f e S.one)
          (Eq.trans (Eq.symm (S.mul_assoc (rep f) (rep e) S.one))
            (S.mul_one (S.mul (rep f) (rep e)))))
    hnc (hfaith (comp e f) (comp f e)
      (Eq.trans h1 (Eq.trans (S.mul_comm (rep e) (rep f)) (Eq.symm h2))))

/-- Even on a 1D line itself, the two simplest constant actions (`E(x) = 0`, `F(x) = 1`)
    are mutually absorbing and noncommuting—so their faithful linear realization requires Dim ≥ 2. -/
def constZero {R : Type u} (S : Scalar1D R) : R → R := fun _ => S.zero
def constOne  {R : Type u} (S : Scalar1D R) : R → R := fun _ => S.one

theorem const_actions_noncommuting_on_1D {R : Type u} (S : Scalar1D R) :
    (∀ x, constZero S (constOne S x) = constZero S x) ∧
    (∀ x, constOne S (constZero S x) = constOne S x) ∧
    (∃ x, constZero S (constOne S x) ≠ constOne S (constZero S x)) :=
  ⟨fun _ => rfl, fun _ => rfl, ⟨S.zero, fun h => S.one_ne_zero (Eq.symm h)⟩⟩

/-- Scalar self-subtraction `D(x) = x - x` erases every nonzero origin onto `0`
    (discarding the retained reference that separates Origin `(0, x)` from Null `(0, 0)`). -/
theorem self_sub_erases_origin {R : Type u} (S : Scalar1D R) (x y : R) :
    sub S x x = sub S y y :=
  Eq.trans (sub_self S x) (Eq.symm (sub_self S y))

end Scalar1D

/-! ## 3. Carrier–Occupant Contrast, Two-Axis Signals (`L × S`), and Transmission -/

/-- Oriented occupation contrast on any carrier `L`. -/
def HasContrast {L : Type u} (O : L → Prop) : Prop :=
  ∃ x y : L, O x ∧ ¬ O y

/-- Empty occupation (`∀ x, ¬ O x`) and total occupation (`∀ x, O x`) both kill contrast identically,
    regardless of whether the carrier `L` is finite or unbounded. -/
theorem empty_and_full_kill_contrast {L : Type u} (O : L → Prop) :
    ((∀ x : L, ¬ O x) → ¬ HasContrast O) ∧
    ((∀ x : L, O x) → ¬ HasContrast O) :=
  ⟨fun hemp ⟨x, _, hx, _⟩ => hemp x hx,
   fun hfull ⟨_, y, _, hny⟩ => hny (hfull y)⟩

/-- Figure–Ground Duality: proper contrast on `O` induces proper contrast on its complement `¬ O`. -/
theorem figure_ground_duality {L : Type u} (O : L → Prop) :
    HasContrast O → HasContrast (fun x => ¬ O x) :=
  fun ⟨x, y, hx, hny⟩ => ⟨y, x, hny, fun hnx => hnx hx⟩

/-- Carrier–Occupant Symmetry (Signal Threshold):
    Any non-constant signal `f : L → S` forces BOTH two distinct carrier positions (`L`)
    AND two distinct state values (`S`); collapsing either axis forces every signal to be constant. -/
theorem signal_requires_two_axes {L : Type u} {S : Type v} :
    (∀ f : L → S, (∃ x y : L, f x ≠ f y) → (∃ x y : L, x ≠ y) ∧ (∃ s₁ s₂ : S, s₁ ≠ s₂)) ∧
    ((∀ x y : L, x = y) ∨ (∀ s₁ s₂ : S, s₁ = s₂) → ∀ (f : L → S) (x y : L), f x = f y) :=
  ⟨fun f ⟨x, y, hne⟩ =>
     ⟨⟨x, y, fun heq => hne (congrArg f heq)⟩,
      ⟨f x, f y, hne⟩⟩,
   fun h f x y =>
     match h with
     | Or.inl hL => congrArg f (hL x y)
     | Or.inr hS => hS (f x) (f y)⟩

/-- Transmission vs. Intrinsic Existence:
    Carrying a distinction to a receiver `rec : X → Rec` cannot separate two states
    if the receiver itself has at most one state (`∀ r₁ r₂ : Rec, r₁ = r₂`). -/
theorem transmission_requires_distinguishing_receiver {X : Type u} {Rec : Type w}
    (h0 : ∀ r₁ r₂ : Rec, r₁ = r₂) (rec : X → Rec) (x y : X) :
    rec x = rec y :=
  h0 (rec x) (rec y)

/-! ## 4. Memoryless Cyclic Return in 1 Coordinate (Returning to `0` Without Carry) -/

def iter {X : Type u} (f : X → X) : Nat → X → X
  | 0,     x => x
  | k + 1, x => f (iter f k x)

def laps (p : Nat) : Nat → Nat
  | 0     => 0
  | m + 1 => laps p m + p

theorem iter_add {X : Type u} (f : X → X) (a : Nat) :
    ∀ (b : Nat) (x : X), iter f (a + b) x = iter f b (iter f a x)
  | 0,     _ => rfl
  | b + 1, x => congrArg f (iter_add f a b x)

/-- Returning to `x₀` after `p` steps without a second carry coordinate makes `0` laps, `1` lap,
    and `m` completed laps read identically (`iter step (laps p m) x₀ = x₀`). -/
theorem cyclic_return_erases_lap_count {X : Type u} (step : X → X) (p : Nat) (x₀ : X)
    (hcyc : iter step p x₀ = x₀) :
    ∀ m : Nat, iter step (laps p m) x₀ = x₀
  | 0     => rfl
  | m + 1 =>
      Eq.trans (iter_add step (laps p m) p x₀)
        (Eq.trans (congrArg (iter step p) (cyclic_return_erases_lap_count step p x₀ hcyc m))
          hcyc)


end OneDim
