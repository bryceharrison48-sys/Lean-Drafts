/-!
# 0D — Zero-Dimensional Collapse & Distinction Threshold (Bare Lean 4 Core)
Zero imports · Zero `sorry` · Zero custom axioms · Zero classical axioms.
-/

universe u v

namespace ZeroDim

/-! ## 1. Primitive Definition of a 0D Carrier (Single-Slot Space) -/

/-- A space `L` is zero-dimensional (0D) as an isolated carrier when it has at most one position
    (requiring 0 internal coordinates to distinguish positions). -/
def IsZeroD (L : Type u) : Prop :=
  ∀ x y : L, x = y

/-- An inhabited 0D point: a single present position `pt` with no second distinct position. -/
structure Point0D (L : Type u) where
  pt     : L
  unique : IsZeroD L

/-- Concrete canonical 0D point (`PUnit.{u + 1} : Type u`), certifying non-vacuity. -/
def canonicalPoint0D : Point0D PUnit.{u + 1} where
  pt := PUnit.unit
  unique := fun x y =>
    match x, y with
    | PUnit.unit, PUnit.unit => rfl

/-- Oriented internal contrast: a predicate `O` that separates at least one occupied position
    from at least one unoccupied position. -/
def HasContrast {L : Type u} (O : L → Prop) : Prop :=
  ∃ x y : L, O x ∧ ¬ O y

/-! ## 2. 0D Single-Slot Collapse (Nonempty Yet Zero Internal Contrast) -/

/-- An inhabited 0D point refutes Global Void (`∀ x, ¬ Actual x`) whenever the point is actual,
    yet admits zero distinct pairs and zero internal contrast. -/
theorem point0D_nonempty_yet_zero_contrast {L : Type u} (P : Point0D L)
    (Actual : L → Prop) (hact : Actual P.pt) :
    (¬ ∀ x, ¬ Actual x) ∧
    (¬ ∃ x y : L, x ≠ y) ∧
    (∀ O : L → Prop, ¬ HasContrast O) :=
  ⟨fun hvoid => hvoid P.pt hact,
   fun ⟨x, y, hne⟩ => hne (P.unique x y),
   fun O ⟨x, y, hx, hny⟩ => hny (Eq.mp (congrArg O (P.unique x y)) hx)⟩

/-- On any 0D carrier, every selection `O` is either all-empty or all-full
    (no proper partial occupation can exist inside a single slot). -/
theorem zeroD_only_empty_or_full {L : Type u} (h0 : IsZeroD L) (O : L → Prop) (x₀ : L) :
    (O x₀ → ∀ y : L, O y) ∧ (¬ O x₀ → ∀ y : L, ¬ O y) :=
  ⟨fun hx y => Eq.mp (congrArg O (h0 x₀ y)) hx,
   fun hnx y hy => hnx (Eq.mp (congrArg O (h0 y x₀)) hy)⟩

/-! ## 3. Multiplicity Erasure ("Writing on Top of Itself") & Action Collapse -/

/-- Repeat an action `f : L → L` finitely many times `k`. -/
def iter {L : Type u} (f : L → L) : Nat → L → L
  | 0,     x => x
  | k + 1, x => f (iter f k x)

/-- Apply a finite list of overwrite actions to a carrier state. -/
def writeHistory {L : Type u} {A : Type v} (write : A → L → L) : List A → L → L
  | [],      x => x
  | a :: as, x => writeHistory write as (write a x)

/-- In 0D, every action equals the identity, all actions commute, and repeating or stacking
    any finite sequence of writes leaves the exact same single state (erasing multiplicity). -/
theorem zeroD_erases_multiplicity_and_order {L : Type u} {A : Type v} (h0 : IsZeroD L) :
    (∀ (f : L → L) (x : L), f x = x) ∧
    (∀ (f g : L → L) (x : L), f (g x) = g (f x)) ∧
    (∀ (f : L → L) (k : Nat) (x : L), iter f k x = x) ∧
    (∀ (write : A → L → L) (h₁ h₂ : List A) (x y : L),
      writeHistory write h₁ x = writeHistory write h₂ y) :=
  ⟨fun f x => h0 (f x) x,
   fun f g x => h0 (f (g x)) (g (f x)),
   fun f k x => h0 (iter f k x) x,
   fun write h₁ h₂ x y => h0 (writeHistory write h₁ x) (writeHistory write h₂ y)⟩

/-- Two-Channel Persistence at a 0D Point:
    stacking writes keeps the 0D position frozen at `P.pt` while an external step counter advances. -/
def run0D {L : Type u} {A : Type v} (write : A → L → L) : List A → L × Nat → L × Nat
  | [],      st => st
  | a :: as, st => run0D write as (write a st.1, st.2 + 1)

def addSteps {A : Type v} : Nat → List A → Nat
  | k, []      => k
  | k, _ :: as => addSteps (k + 1) as

theorem zeroD_state_frozen_while_steps_advance {L : Type u} {A : Type v}
    (P : Point0D L) (write : A → L → L) :
    ∀ (hs : List A) (k : Nat), run0D write hs (P.pt, k) = (P.pt, addSteps k hs)
  | [],      _ => rfl
  | a :: as, k =>
      Eq.trans
        (congrArg (fun z => run0D write as (z, k + 1)) (P.unique (write a P.pt) P.pt))
        (zeroD_state_frozen_while_steps_advance P write as (k + 1))

/-! ## 4. Impossibility of Signals, Strict Advance, and Nontrivial Arithmetic in 0D -/

/-- A 0D carrier can neither send a non-constant signal (`L → S`), nor serve as a distinguishing
    receiver (`S → L`), nor accept an injection from any space with two distinct elements. -/
theorem zeroD_blocks_signals_and_encoding {L : Type u} {S : Type v} (h0 : IsZeroD L) :
    (∀ (f : L → S) (x y : L), f x = f y) ∧
    (∀ (r : S → L) (a b : S), r a = r b) ∧
    (∀ (enc : S → L), (∀ a b, enc a = enc b → a = b) → ¬ ∃ a b : S, a ≠ b) :=
  ⟨fun f x y => congrArg f (h0 x y),
   fun r a b => h0 (r a) (r b),
   fun enc hinj ⟨a, b, hne⟩ => hne (hinj a b (h0 (enc a) (enc b)))⟩

/-- Strict advance (`∀ x, lt x (S x)`) is impossible on an inhabited 0D point:
    open counting cannot occur inside 0D. -/
theorem zeroD_forbids_strict_advance {L : Type u} (P : Point0D L)
    (lt : L → L → Prop) (S : L → L) (hirr : ∀ x, ¬ lt x x) :
    ¬ (∀ x, lt x (S x)) :=
  fun hadv => hirr P.pt (Eq.mp (congrArg (lt P.pt) (P.unique (S P.pt) P.pt)) (hadv P.pt))

/-- Any arithmetic system (`0, 1, +`) squeezed into a 0D carrier collapses `1 = 0`,
    `1 + 1 = 1`, and `∀ x, x = 0`. -/
theorem zeroD_collapses_arithmetic {L : Type u} (h0 : IsZeroD L)
    (zero one : L) (add : L → L → L) :
    one = zero ∧ add one one = one ∧ (∀ x : L, x = zero) :=
  ⟨h0 one zero, h0 (add one one) one, fun x => h0 x zero⟩

/-! ## 5. Forced Escape From 0D (Any Distinction Forces Leaving 0D) -/

/-- Any distinct pair, internal contrast, or non-constant signal refutes 0D. -/
theorem distinction_refutes_zeroD {L : Type u} {S : Type v} :
    ((∃ x y : L, x ≠ y) → ¬ IsZeroD L) ∧
    ((∃ O : L → Prop, HasContrast O) → ¬ IsZeroD L) ∧
    ((∃ f : L → S, ∃ x y : L, f x ≠ f y) → ¬ IsZeroD L) :=
  ⟨fun ⟨x, y, hne⟩ h0 => hne (h0 x y),
   fun ⟨O, x, y, hx, hny⟩ h0 => hny (Eq.mp (congrArg O (h0 x y)) hx),
   fun ⟨f, x, y, hne⟩ h0 => hne (congrArg f (h0 x y))⟩

/-! ## 6. 0D Extent vs. 0D Point-Count (Algebraic Mirror & the `0^0` Seam) -/

/-- Minimal algebraic domain governing uniform dimensional scaling `V (d₁ + d₂) b = V d₁ b * V d₂ b`. -/
structure ScaleDomain (R : Type u) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  add_comm    : ∀ a b, add a b = add b a
  add_zero    : ∀ a, add a zero = a
  add_neg     : ∀ a, add a (neg a) = zero
  add_cancel  : ∀ a b c, add a b = add a c → b = c
  mul_one     : ∀ a, mul a one = a
  distrib_l   : ∀ x a b, mul x (add a b) = add (mul x a) (mul x b)
  no_zero_div : ∀ a b, mul a b = zero → a = zero ∨ b = zero

namespace ScaleDomain

theorem mul_zero {R : Type u} (D : ScaleDomain R) (a : R) : D.mul a D.zero = D.zero :=
  D.add_cancel (D.mul a D.zero) (D.mul a D.zero) D.zero
    (Eq.trans (Eq.symm (D.distrib_l a D.zero D.zero))
      (Eq.trans (congrArg (D.mul a) (D.add_zero D.zero)) (Eq.symm (D.add_zero (D.mul a D.zero)))))

theorem mul_neg {R : Type u} (D : ScaleDomain R) (a b : R) :
    D.mul a (D.neg b) = D.neg (D.mul a b) :=
  D.add_cancel (D.mul a b) (D.mul a (D.neg b)) (D.neg (D.mul a b))
    (Eq.trans (Eq.symm (D.distrib_l a b (D.neg b)))
      (Eq.trans (congrArg (D.mul a) (D.add_neg b))
        (Eq.trans (mul_zero D a) (Eq.symm (D.add_neg (D.mul a b))))))

theorem eq_of_add_neg_zero {R : Type u} (D : ScaleDomain R) (a b : R)
    (h : D.add a (D.neg b) = D.zero) : a = b :=
  D.add_cancel (D.neg b) a b
    (Eq.trans (D.add_comm (D.neg b) a)
      (Eq.trans h (Eq.trans (Eq.symm (D.add_neg b)) (D.add_comm b (D.neg b)))))

end ScaleDomain

/-- Uniform `d`-dimensional measure: `V 1 b = b` and `V (d₁ + d₂) b = V d₁ b * V d₂ b`. -/
structure DimScale {R : Type u} (D : ScaleDomain R) where
  V     : Nat → R → R
  V_one : ∀ b, V 1 b = b
  V_add : ∀ d₁ d₂ b, V (d₁ + d₂) b = D.mul (V d₁ b) (V d₂ b)

namespace DimScale

/-- Zero extent (0D point measured in any positive dimension `d + 1 ≥ 1`) has measure `0`. -/
theorem zero_extent_in_pos_dim {R : Type u} {D : ScaleDomain R} (M : DimScale D) (d : Nat) :
    M.V (d + 1) D.zero = D.zero :=
  Eq.trans (M.V_add d 1 D.zero)
    (Eq.trans (congrArg (D.mul (M.V d D.zero)) (M.V_one D.zero))
      (D.mul_zero (M.V d D.zero)))

/-- Dropping to 0D is idempotent: `V 0 b * V 0 b = V 0 b`. -/
theorem zeroD_idempotent {R : Type u} {D : ScaleDomain R} (M : DimScale D) (b : R) :
    D.mul (M.V 0 b) (M.V 0 b) = M.V 0 b :=
  Eq.symm (M.V_add 0 0 b)

/-- Every 0D measure value lies strictly in `{0, 1}`. -/
theorem zeroD_dichotomy {R : Type u} {D : ScaleDomain R} (M : DimScale D) (b : R) :
    M.V 0 b = D.zero ∨ M.V 0 b = D.one :=
  have hprod : D.mul (M.V 0 b) (D.add (M.V 0 b) (D.neg D.one)) = D.zero :=
    Eq.trans (D.distrib_l (M.V 0 b) (M.V 0 b) (D.neg D.one))
      (Eq.trans
        (congrArg (fun z => D.add z (D.mul (M.V 0 b) (D.neg D.one))) (zeroD_idempotent M b))
        (Eq.trans
          (congrArg (D.add (M.V 0 b)) (D.mul_neg (M.V 0 b) D.one))
          (Eq.trans
            (congrArg (fun z => D.add (M.V 0 b) (D.neg z)) (D.mul_one (M.V 0 b)))
            (D.add_neg (M.V 0 b)))))
  match D.no_zero_div (M.V 0 b) (D.add (M.V 0 b) (D.neg D.one)) hprod with
  | Or.inl h0 => Or.inl h0
  | Or.inr h1 => Or.inr (D.eq_of_add_neg_zero (M.V 0 b) D.one h1)

/-- For every nonzero side `b ≠ 0`, dropping to 0D uniquely forces `V 0 b = 1` (one 0D location). -/
theorem zeroD_count_of_nonzero {R : Type u} {D : ScaleDomain R} (M : DimScale D)
    (b : R) (hb : b ≠ D.zero) : M.V 0 b = D.one :=
  match zeroD_dichotomy M b with
  | Or.inr h1 => h1
  | Or.inl h0 =>
      False.elim (hb
        (Eq.trans (Eq.symm (M.V_one b))
          (Eq.trans (M.V_add 1 0 b)
            (Eq.trans (congrArg (fun z => D.mul z (M.V 0 b)) (M.V_one b))
              (Eq.trans (congrArg (D.mul b) h0) (D.mul_zero b))))))

/-- The `0^0` seam: at `(d, b) = (0, 0)`, 0D scaling forces `V 0 0 ∈ {0, 1}`
    (zero extent vs. one 0D location). -/
theorem zeroD_zero_seam {R : Type u} {D : ScaleDomain R} (M : DimScale D) :
    M.V 0 D.zero = D.zero ∨ M.V 0 D.zero = D.one :=
  zeroD_dichotomy M D.zero

end DimScale

end ZeroDim
