/-!
# Invariant Mechanics — Mathematical Correspondence Formalization (Zero-Import Lean 4 Core)

Publication-grade standalone formalization in pure Lean 4 Core (`Init` only).
- Zero imports (no Mathlib, no Batteries, no external dependencies).
- Zero `sorry`, zero `admit`, zero custom axioms, zero `Classical.choice`,
  zero `propext`, zero `Quot.sound`.
- Universe-polymorphic (`Type u`) across all pure-logic, algebraic, and dimensional layers.
- Minimal decoupled algebraic hierarchy:
  1. `AddCancelSemiring` (no `mul_assoc`, no `mul_comm`, no `1 ≠ 0`)
  2. `AssocSemiring` (adds `mul_assoc` only where multiplicative chains/powers require it)
  3. `SignedRing` (derives `add_left_cancel` from `add_neg`; no `mul_comm`, no `no_zero_divisors`)
  4. `SignedDomain` (adds `mul_comm` and `no_zero_divisors`)
- Independent `DimMeasure` correspondence and `0^0 ∈ {0, 1}` dichotomy.
- Concrete non-vacuity models (`Nat0`, `ZCore`, `F3`) and sharpness witnesses (`ZeroRing`, `F2`, `BoolMax`).
-/

universe u

namespace InvariantMechanics

/-! ## Section 0: Pure-Logic Floor (Existence, Negation Saturation, Strict Advance, 0D Collapse) -/

/-- Any actual occurrence refutes Global Void (`∀ x, ¬ Actual x`). -/
theorem exists_refutes_void {α : Type u} (Actual : α → Prop) (a : α) (ha : Actual a) :
    ¬ (∀ x, ¬ Actual x) :=
  fun h => h a ha

/-- On any nonempty carrier with a truth-flipping negation, neither All-True nor All-False holds. -/
theorem negation_forbids_all_true_and_all_false {α : Type u} (a : α)
    (neg : α → α) (T : α → Prop) (hneg : ∀ x, T (neg x) ↔ ¬ T x) :
    (¬ ∀ x, T x) ∧ (¬ ∀ x, ¬ T x) := by
  constructor
  · intro hall
    exact (hneg a).mp (hall (neg a)) (hall a)
  · intro hnone
    exact hnone (neg a) ((hneg a).mpr (hnone a))

/-- Strict advance (`∀ x, lt x (S x)`) excludes any completed maximal element `M`. -/
theorem no_max_under_strict_advance {α : Type u} (lt : α → α → Prop) (S : α → α)
    (hirr : ∀ x, ¬ lt x x)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (hadv : ∀ x, lt x (S x)) :
    ¬ ∃ M, ∀ x, x = M ∨ lt x M := by
  intro h
  cases h with
  | intro M hM =>
    cases hM (S M) with
    | inl heq =>
      have h1 : lt M (S M) := hadv M
      rw [heq] at h1
      exact hirr M h1
    | inr hlt =>
      exact hirr M (htrans M (S M) M (hadv M) hlt)

/-- Pre-numerical erasing action (maps every predicate to constantly `False`). -/
def eraseAction {X : Type u} : (X → Prop) → (X → Prop) := fun _ _ => False

/-- Pre-numerical filling action (maps every predicate to constantly `True`). -/
def fillAction {X : Type u} : (X → Prop) → (X → Prop) := fun _ _ => True

/-- Execution order separates empty collapse (`eraseAction`) from total collapse (`fillAction`)
    on any nonempty carrier, prior to introducing numbers. -/
theorem order_separates_extremes {X : Type u} (x₀ : X) (S : X → Prop) :
    eraseAction (fillAction S) ≠ fillAction (eraseAction S) := by
  intro h
  have hx : eraseAction (fillAction S) x₀ = fillAction (eraseAction S) x₀ :=
    congrArg (fun f => f x₀) h
  exact Eq.mpr hx True.intro

/-- Subsingleton contrast collapse: on any carrier with at most one slot (`∀ x y, x = y`),
    no two elements are distinct and every subset selection has empty contrast. -/
theorem subsingleton_contrast_collapse {α : Type u} (hsub : ∀ x y : α, x = y) :
    (¬ ∃ x y : α, x ≠ y) ∧ (∀ O : α → Prop, ∀ x y : α, ¬ (O x ∧ ¬ O y)) := by
  constructor
  · intro h
    cases h with
    | intro x hx =>
      cases hx with
      | intro y hne => exact hne (hsub x y)
  · intro O x y hxy
    have heq : x = y := hsub x y
    rw [heq] at hxy
    exact hxy.2 hxy.1

/-- Specialized 0D single-slot collapse on `PUnit.{u + 1} : Type u`. -/
theorem zeroD_single_slot_collapse :
    (¬ ∃ x y : PUnit.{u + 1}, x ≠ y) ∧
    (∀ O : PUnit.{u + 1} → Prop, ∀ x y : PUnit.{u + 1}, ¬ (O x ∧ ¬ O y)) :=
  subsingleton_contrast_collapse (fun x y => by cases x; cases y; rfl)
  /-! ## Section 1A: Zero-Free Counting & Fractions (`PosNat`, `PosRat`) -/

/-- Right cancellation on `Nat`, proved directly because the core lemma uses `propext`. -/
private theorem nat_add_right_cancel {a b : Nat} : ∀ {c : Nat}, a + c = b + c → a = b
  | 0,     h => h
  | _ + 1, h => nat_add_right_cancel (Nat.succ.inj h)

/-- Pure positive counting numbers `1, 2, 3, ...` with no `0` constructor. -/
inductive PosNat : Type where
  | one : PosNat
  | succ : PosNat → PosNat

namespace PosNat

def posAdd : PosNat → PosNat → PosNat
  | a, one    => succ a
  | a, succ b => succ (posAdd a b)

def posMul : PosNat → PosNat → PosNat
  | a, one    => a
  | a, succ b => posAdd (posMul a b) a

def toNat : PosNat → Nat
  | one    => 1
  | succ n => n.toNat + 1

def ofSucc : Nat → PosNat
  | 0     => one
  | n + 1 => succ (ofSucc n)

theorem toNat_ofSucc : ∀ n : Nat, (ofSucc n).toNat = n + 1
  | 0     => rfl
  | n + 1 => congrArg Nat.succ (toNat_ofSucc n)

theorem toNat_ne_zero : ∀ n : PosNat, n.toNat ≠ 0
  | one    => fun h => Nat.noConfusion h
  | succ _ => fun h => Nat.noConfusion h

theorem toNat_pos : ∀ n : PosNat, 1 ≤ n.toNat
  | one    => Nat.le_refl 1
  | succ m => Nat.le_succ_of_le (toNat_pos m)

theorem toNat_injective : ∀ a b : PosNat, a.toNat = b.toNat → a = b
  | one,    one,    _ => rfl
  | one,    succ b, h => False.elim (toNat_ne_zero b (Nat.succ.inj h.symm))
  | succ a, one,    h => False.elim (toNat_ne_zero a (Nat.succ.inj h))
  | succ a, succ b, h => congrArg succ (toNat_injective a b (Nat.succ.inj h))

theorem toNat_add (a : PosNat) : ∀ b : PosNat, (posAdd a b).toNat = a.toNat + b.toNat
  | one    => rfl
  | succ b => by
      change (posAdd a b).toNat + 1 = a.toNat + (b.toNat + 1)
      rw [toNat_add a b, Nat.add_assoc]

theorem toNat_mul (a : PosNat) : ∀ b : PosNat, (posMul a b).toNat = a.toNat * b.toNat
  | one    => (Nat.mul_one a.toNat).symm
  | succ b => by
      change (posAdd (posMul a b) a).toNat = a.toNat * (b.toNat + 1)
      rw [toNat_add, toNat_mul a b, Nat.mul_succ]

/-- Strict order on `PosNat` defined without `0`. -/
inductive PosLt : PosNat → PosNat → Prop where
  | base {a : PosNat}   : PosLt a (succ a)
  | step {a b : PosNat} : PosLt a b → PosLt a (succ b)

theorem posLt_trans {a b c : PosNat} (hab : PosLt a b) : PosLt b c → PosLt a c
  | PosLt.base     => PosLt.step hab
  | PosLt.step hbc => PosLt.step (posLt_trans hab hbc)

theorem posLt_pred {a b : PosNat} : PosLt (succ a) (succ b) → PosLt a b
  | PosLt.base   => PosLt.base
  | PosLt.step h => posLt_trans PosLt.base h

theorem posLt_irrefl : ∀ a : PosNat, ¬ PosLt a a
  | one,    h => nomatch h
  | succ a, h => posLt_irrefl a (posLt_pred h)

theorem posLt_one_succ : ∀ a : PosNat, PosLt one (succ a)
  | one    => PosLt.base
  | succ a => PosLt.step (posLt_one_succ a)

theorem posLt_succ_succ {a b : PosNat} : PosLt a b → PosLt (succ a) (succ b)
  | PosLt.base   => PosLt.base
  | PosLt.step h => PosLt.step (posLt_succ_succ h)

theorem posLt_posAdd_right (a : PosNat) : ∀ b : PosNat, PosLt a (posAdd a b)
  | one    => PosLt.base
  | succ b => PosLt.step (posLt_posAdd_right a b)

theorem posLt_posAdd_left (a : PosNat) : ∀ b : PosNat, PosLt b (posAdd a b)
  | one    => posLt_one_succ a
  | succ b => posLt_succ_succ (posLt_posAdd_left a b)

/-- Simultaneous additive exclusion of `0` and additive `∞` in `PosNat`: `a + b ≠ a`. -/
theorem no_zero_and_no_add_infinity (a b : PosNat) : posAdd a b ≠ a :=
  fun h => posLt_irrefl a (Eq.mp (congrArg (PosLt a) h) (posLt_posAdd_right a b))

/-- Simultaneous multiplicative exclusion of `0` and multiplicative `∞` in `PosNat`: `a * (b + 1) ≠ a`. -/
theorem no_zero_and_no_mul_infinity (a b : PosNat) : posMul a (succ b) ≠ a :=
  fun h => posLt_irrefl a (Eq.mp (congrArg (PosLt a) h) (posLt_posAdd_left (posMul a b) a))

/-- Unbounded finite stepping without a completed infinite element in `PosNat`. -/
theorem no_max_posNat :
    (∀ n : PosNat, PosLt n (succ n)) ∧ ¬ (∃ M : PosNat, ∀ n : PosNat, n = M ∨ PosLt n M) :=
  ⟨fun _ => PosLt.base,
   no_max_under_strict_advance PosLt succ posLt_irrefl (fun _ _ _ => posLt_trans) (fun _ => PosLt.base)⟩

theorem posAdd_one_left : ∀ b : PosNat, posAdd one b = succ b
  | one    => rfl
  | succ b => congrArg succ (posAdd_one_left b)

theorem posAdd_succ_left (a : PosNat) : ∀ b : PosNat, posAdd (succ a) b = succ (posAdd a b)
  | one    => rfl
  | succ b => congrArg succ (posAdd_succ_left a b)

theorem posAdd_comm (a : PosNat) : ∀ b : PosNat, posAdd a b = posAdd b a
  | one    => (posAdd_one_left a).symm
  | succ b => Eq.trans (congrArg succ (posAdd_comm a b)) (posAdd_succ_left b a).symm

theorem posAdd_assoc (a b : PosNat) : ∀ c : PosNat, posAdd (posAdd a b) c = posAdd a (posAdd b c)
  | one    => rfl
  | succ c => congrArg succ (posAdd_assoc a b c)

theorem posAdd_right_cancel : ∀ (c a b : PosNat), posAdd a c = posAdd b c → a = b
  | one,    _, _, h => PosNat.succ.inj h
  | succ c, a, b, h => posAdd_right_cancel c a b (PosNat.succ.inj h)

theorem posAdd_left_cancel (c a b : PosNat) (h : posAdd c a = posAdd c b) : a = b := by
  rw [posAdd_comm c a, posAdd_comm c b] at h
  exact posAdd_right_cancel c a b h

theorem posMul_one_left : ∀ b : PosNat, posMul one b = b
  | one    => rfl
  | succ b => congrArg succ (posMul_one_left b)

theorem posMul_one_right (a : PosNat) : posMul a one = a := rfl

theorem posMul_succ_left (a : PosNat) :
    ∀ b : PosNat, posMul (succ a) b = posAdd (posMul a b) b
  | one    => rfl
  | succ b => by
      have hswap : posAdd (posAdd (posMul a b) b) a = posAdd (posAdd (posMul a b) a) b :=
        Eq.trans (posAdd_assoc (posMul a b) b a)
          (Eq.trans (congrArg (posAdd (posMul a b)) (posAdd_comm b a))
            (posAdd_assoc (posMul a b) a b).symm)
      exact congrArg succ
        (Eq.trans (congrArg (fun z => posAdd z a) (posMul_succ_left a b)) hswap)

theorem posMul_comm (a : PosNat) : ∀ b : PosNat, posMul a b = posMul b a
  | one    => (posMul_one_left a).symm
  | succ b =>
      Eq.trans (congrArg (fun z => posAdd z a) (posMul_comm a b))
        (posMul_succ_left b a).symm

theorem posMul_left_distrib (a b : PosNat) :
    ∀ c : PosNat, posMul a (posAdd b c) = posAdd (posMul a b) (posMul a c)
  | one    => rfl
  | succ c => by
      change posAdd (posMul a (posAdd b c)) a = posAdd (posMul a b) (posAdd (posMul a c) a)
      rw [posMul_left_distrib a b c, posAdd_assoc]

theorem posMul_right_distrib (a b c : PosNat) :
    posMul (posAdd a b) c = posAdd (posMul a c) (posMul b c) := by
  rw [posMul_comm (posAdd a b) c, posMul_left_distrib c a b, posMul_comm c a, posMul_comm c b]

theorem posMul_assoc (a b : PosNat) :
    ∀ c : PosNat, posMul (posMul a b) c = posMul a (posMul b c)
  | one    => rfl
  | succ c => by
      change posAdd (posMul (posMul a b) c) (posMul a b) = posMul a (posAdd (posMul b c) b)
      rw [posMul_assoc a b c, posMul_left_distrib]

theorem posMul_interchange (a b c d : PosNat) :
    posMul (posMul a b) (posMul c d) = posMul (posMul a c) (posMul b d) := by
  calc posMul (posMul a b) (posMul c d)
      = posMul a (posMul b (posMul c d)) := posMul_assoc a b (posMul c d)
    _ = posMul a (posMul (posMul b c) d) := by rw [← posMul_assoc b c d]
    _ = posMul a (posMul (posMul c b) d) := by rw [posMul_comm b c]
    _ = posMul a (posMul c (posMul b d)) := by rw [posMul_assoc c b d]
    _ = posMul (posMul a c) (posMul b d) := (posMul_assoc a c (posMul b d)).symm

theorem posLt_exists_add {a b : PosNat} : PosLt a b → ∃ d : PosNat, posAdd a d = b
  | PosLt.base   => ⟨one, rfl⟩
  | PosLt.step h =>
      match posLt_exists_add h with
      | ⟨d, hd⟩ => ⟨succ d, congrArg succ hd⟩

theorem posLt_trichotomy : ∀ a b : PosNat, a = b ∨ PosLt a b ∨ PosLt b a
  | one,    one    => Or.inl rfl
  | one,    succ b => Or.inr (Or.inl (posLt_one_succ b))
  | succ a, one    => Or.inr (Or.inr (posLt_one_succ a))
  | succ a, succ b =>
      match posLt_trichotomy a b with
      | Or.inl h          => Or.inl (congrArg succ h)
      | Or.inr (Or.inl h) => Or.inr (Or.inl (posLt_succ_succ h))
      | Or.inr (Or.inr h) => Or.inr (Or.inr (posLt_succ_succ h))

theorem posMul_left_cancel (c a b : PosNat) (h : posMul c a = posMul c b) : a = b := by
  cases posLt_trichotomy a b with
  | inl heq => exact heq
  | inr hord =>
    cases hord with
    | inl hlt =>
      cases posLt_exists_add hlt with
      | intro d hd =>
        have hbad : posAdd (posMul c a) (posMul c d) = posMul c a := by
          rw [← posMul_left_distrib, hd, h]
        exact False.elim (no_zero_and_no_add_infinity (posMul c a) (posMul c d) hbad)
    | inr hgt =>
      cases posLt_exists_add hgt with
      | intro d hd =>
        have hbad : posAdd (posMul c b) (posMul c d) = posMul c b := by
          rw [← posMul_left_distrib, hd, ← h]
        exact False.elim (no_zero_and_no_add_infinity (posMul c b) (posMul c d) hbad)

theorem posMul_right_cancel (c a b : PosNat) (h : posMul a c = posMul b c) : a = b := by
  rw [posMul_comm a c, posMul_comm b c] at h
  exact posMul_left_cancel c a b h

end PosNat

/-- Pure positive fractions with 100% total, singularity-free division. -/
structure PosRat : Type where
  num : PosNat
  den : PosNat

namespace PosRat

open PosNat

def prEq (x y : PosRat) : Prop :=
  posMul x.num y.den = posMul y.num x.den

def prOne : PosRat := ⟨one, one⟩

def prAdd (x y : PosRat) : PosRat :=
  ⟨posAdd (posMul x.num y.den) (posMul y.num x.den), posMul x.den y.den⟩

def prMul (x y : PosRat) : PosRat :=
  ⟨posMul x.num y.num, posMul x.den y.den⟩

def prInv (y : PosRat) : PosRat :=
  ⟨y.den, y.num⟩

def prDiv (x y : PosRat) : PosRat :=
  prMul x (prInv y)

theorem prEq_refl (x : PosRat) : prEq x x := rfl

theorem prEq_symm {x y : PosRat} (h : prEq x y) : prEq y x := h.symm

theorem prEq_trans {x y z : PosRat} (hxy : prEq x y) (hyz : prEq y z) : prEq x z := by
  apply posMul_left_cancel y.den
  calc posMul y.den (posMul x.num z.den)
      = posMul (posMul y.den x.num) z.den := (posMul_assoc y.den x.num z.den).symm
    _ = posMul (posMul x.num y.den) z.den := by rw [posMul_comm y.den x.num]
    _ = posMul (posMul y.num x.den) z.den := by rw [hxy]
    _ = posMul (posMul x.den y.num) z.den := by rw [posMul_comm y.num x.den]
    _ = posMul x.den (posMul y.num z.den) := posMul_assoc x.den y.num z.den
    _ = posMul x.den (posMul z.num y.den) := by rw [hyz]
    _ = posMul (posMul x.den z.num) y.den := (posMul_assoc x.den z.num y.den).symm
    _ = posMul y.den (posMul x.den z.num) := posMul_comm _ y.den
    _ = posMul y.den (posMul z.num x.den) := by rw [posMul_comm x.den z.num]

theorem prInv_congr {y₁ y₂ : PosRat} (hy : prEq y₁ y₂) : prEq (prInv y₁) (prInv y₂) := by
  change posMul y₁.den y₂.num = posMul y₂.den y₁.num
  rw [posMul_comm y₁.den y₂.num, posMul_comm y₂.den y₁.num]
  exact hy.symm

theorem prMul_congr {x₁ x₂ y₁ y₂ : PosRat} (hx : prEq x₁ x₂) (hy : prEq y₁ y₂) :
    prEq (prMul x₁ y₁) (prMul x₂ y₂) := by
  change posMul (posMul x₁.num y₁.num) (posMul x₂.den y₂.den) =
         posMul (posMul x₂.num y₂.num) (posMul x₁.den y₁.den)
  rw [posMul_interchange, hx, hy, ← posMul_interchange]

theorem prDiv_congr {x₁ x₂ y₁ y₂ : PosRat} (hx : prEq x₁ x₂) (hy : prEq y₁ y₂) :
    prEq (prDiv x₁ y₁) (prDiv x₂ y₂) :=
  prMul_congr hx (prInv_congr hy)

theorem prAdd_congr {x₁ x₂ y₁ y₂ : PosRat} (hx : prEq x₁ x₂) (hy : prEq y₁ y₂) :
    prEq (prAdd x₁ y₁) (prAdd x₂ y₂) := by
  change posMul (posAdd (posMul x₁.num y₁.den) (posMul y₁.num x₁.den)) (posMul x₂.den y₂.den) =
         posMul (posAdd (posMul x₂.num y₂.den) (posMul y₂.num x₂.den)) (posMul x₁.den y₁.den)
  rw [posMul_right_distrib, posMul_right_distrib]
  have h1 : posMul (posMul x₁.num y₁.den) (posMul x₂.den y₂.den) =
            posMul (posMul x₂.num y₂.den) (posMul x₁.den y₁.den) := by
    calc posMul (posMul x₁.num y₁.den) (posMul x₂.den y₂.den)
        = posMul (posMul x₁.num x₂.den) (posMul y₁.den y₂.den) := posMul_interchange _ _ _ _
      _ = posMul (posMul x₂.num x₁.den) (posMul y₂.den y₁.den) := by rw [hx, posMul_comm y₁.den y₂.den]
      _ = posMul (posMul x₂.num y₂.den) (posMul x₁.den y₁.den) := posMul_interchange _ _ _ _
  have h2 : posMul (posMul y₁.num x₁.den) (posMul x₂.den y₂.den) =
            posMul (posMul y₂.num x₂.den) (posMul x₁.den y₁.den) := by
    calc posMul (posMul y₁.num x₁.den) (posMul x₂.den y₂.den)
        = posMul (posMul y₁.num x₁.den) (posMul y₂.den x₂.den) := by rw [posMul_comm x₂.den y₂.den]
      _ = posMul (posMul y₁.num y₂.den) (posMul x₁.den x₂.den) := posMul_interchange _ _ _ _
      _ = posMul (posMul y₂.num y₁.den) (posMul x₂.den x₁.den) := by rw [hy, posMul_comm x₁.den x₂.den]
      _ = posMul (posMul y₂.num x₂.den) (posMul y₁.den x₁.den) := posMul_interchange _ _ _ _
      _ = posMul (posMul y₂.num x₂.den) (posMul x₁.den y₁.den) := by rw [posMul_comm y₁.den x₁.den]
  rw [h1, h2]

/-- Without `0`, `x / x = 1` holds unconditionally for every positive fraction. -/
theorem prDiv_self_eq_one (x : PosRat) : prEq (prDiv x x) prOne := by
  change posMul (posMul x.num x.den) one = posMul one (posMul x.den x.num)
  rw [posMul_one_right, posMul_one_left, posMul_comm]

/-- Without `0`, `(x / y) * y = x` holds unconditionally for every `x, y`. -/
theorem prDiv_mul_cancel (x y : PosRat) : prEq (prMul (prDiv x y) y) x := by
  change posMul (posMul (posMul x.num y.den) y.num) x.den =
         posMul x.num (posMul (posMul x.den y.num) y.den)
  calc posMul (posMul (posMul x.num y.den) y.num) x.den
      = posMul (posMul x.num (posMul y.den y.num)) x.den := by rw [posMul_assoc x.num y.den y.num]
    _ = posMul x.num (posMul (posMul y.den y.num) x.den) := posMul_assoc _ _ _
    _ = posMul x.num (posMul x.den (posMul y.den y.num)) := by rw [posMul_comm (posMul y.den y.num) x.den]
    _ = posMul x.num (posMul x.den (posMul y.num y.den)) := by rw [posMul_comm y.den y.num]
    _ = posMul x.num (posMul (posMul x.den y.num) y.den) := by rw [← posMul_assoc x.den y.num y.den]

/-- Without `0`, `x / y = 1 ↔ x = y` holds unconditionally. -/
theorem prDiv_eq_one_iff_eq (x y : PosRat) : prEq (prDiv x y) prOne ↔ prEq x y := by
  have hrhs : posMul one (posMul x.den y.num) = posMul y.num x.den :=
    Eq.trans (posMul_one_left (posMul x.den y.num)) (posMul_comm x.den y.num)
  exact ⟨fun h => Eq.trans h hrhs, fun h => Eq.trans h hrhs.symm⟩

end PosRat
/-! ## Section 1B: Zero-Free `1`–`9` Numeration (`Digit9`, `Bij9` Bijection) -/

/-- Nine nonzero digits `1`–`9` (strictly zero-free alphabet). -/
inductive Digit9 : Type where
  | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9

namespace Digit9

def valPos : Digit9 → PosNat
  | d1 => PosNat.one
  | d2 => PosNat.succ PosNat.one
  | d3 => PosNat.succ (PosNat.succ PosNat.one)
  | d4 => PosNat.succ (PosNat.succ (PosNat.succ PosNat.one))
  | d5 => PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ PosNat.one)))
  | d6 => PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ PosNat.one))))
  | d7 => PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ PosNat.one)))))
  | d8 => PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ PosNat.one))))))
  | d9 => PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ (PosNat.succ PosNat.one)))))))

def valNat : Digit9 → Nat
  | d1 => 1 | d2 => 2 | d3 => 3
  | d4 => 4 | d5 => 5 | d6 => 6
  | d7 => 7 | d8 => 8 | d9 => 9

private def fromNat : Nat → Digit9
  | 1 => d1 | 2 => d2 | 3 => d3
  | 4 => d4 | 5 => d5 | 6 => d6
  | 7 => d7 | 8 => d8 | _ => d9

private theorem fromNat_valNat (d : Digit9) : fromNat d.valNat = d := by
  cases d <;> rfl

theorem toNat_valPos (d : Digit9) : (valPos d).toNat = d.valNat := by
  cases d <;> rfl

theorem valNat_pos (d : Digit9) : 1 ≤ d.valNat := by
  rw [← toNat_valPos]
  exact PosNat.toNat_pos (valPos d)

private theorem le_of_add_eq {a b k : Nat} (h : a + k = b) : a ≤ b := by
  rw [← h]
  exact Nat.le_add_right a k

theorem valNat_le_nine (d : Digit9) : d.valNat ≤ 9 := by
  cases d with
  | d1 => exact le_of_add_eq (k := 8) rfl
  | d2 => exact le_of_add_eq (k := 7) rfl
  | d3 => exact le_of_add_eq (k := 6) rfl
  | d4 => exact le_of_add_eq (k := 5) rfl
  | d5 => exact le_of_add_eq (k := 4) rfl
  | d6 => exact le_of_add_eq (k := 3) rfl
  | d7 => exact le_of_add_eq (k := 2) rfl
  | d8 => exact le_of_add_eq (k := 1) rfl
  | d9 => exact Nat.le_refl 9

theorem valNat_inj {d₁ d₂ : Digit9} (h : d₁.valNat = d₂.valNat) : d₁ = d₂ := by
  rw [← fromNat_valNat d₁, ← fromNat_valNat d₂, h]

end Digit9

/-- Non-empty bijective base-9 numerals using strictly digits `1`–`9` (least-significant first). -/
inductive Bij9 : Type where
  | single : Digit9 → Bij9
  | cons   : Digit9 → Bij9 → Bij9

namespace Bij9

def ninePos : PosNat := Digit9.valPos Digit9.d9

def valBij9 : Bij9 → PosNat
  | single d => Digit9.valPos d
  | cons d r => PosNat.posAdd (PosNat.posMul ninePos (valBij9 r)) (Digit9.valPos d)

def incBij9 : Bij9 → Bij9
  | single Digit9.d1 => single Digit9.d2
  | single Digit9.d2 => single Digit9.d3
  | single Digit9.d3 => single Digit9.d4
  | single Digit9.d4 => single Digit9.d5
  | single Digit9.d5 => single Digit9.d6
  | single Digit9.d6 => single Digit9.d7
  | single Digit9.d7 => single Digit9.d8
  | single Digit9.d8 => single Digit9.d9
  | single Digit9.d9 => cons Digit9.d1 (single Digit9.d1)
  | cons Digit9.d1 r => cons Digit9.d2 r
  | cons Digit9.d2 r => cons Digit9.d3 r
  | cons Digit9.d3 r => cons Digit9.d4 r
  | cons Digit9.d4 r => cons Digit9.d5 r
  | cons Digit9.d5 r => cons Digit9.d6 r
  | cons Digit9.d6 r => cons Digit9.d7 r
  | cons Digit9.d7 r => cons Digit9.d8 r
  | cons Digit9.d8 r => cons Digit9.d9 r
  | cons Digit9.d9 r => cons Digit9.d1 (incBij9 r)

theorem valBij9_incBij9 : ∀ s : Bij9, valBij9 (incBij9 s) = PosNat.succ (valBij9 s)
  | single Digit9.d1 => rfl
  | single Digit9.d2 => rfl
  | single Digit9.d3 => rfl
  | single Digit9.d4 => rfl
  | single Digit9.d5 => rfl
  | single Digit9.d6 => rfl
  | single Digit9.d7 => rfl
  | single Digit9.d8 => rfl
  | single Digit9.d9 => rfl
  | cons Digit9.d1 _ => rfl
  | cons Digit9.d2 _ => rfl
  | cons Digit9.d3 _ => rfl
  | cons Digit9.d4 _ => rfl
  | cons Digit9.d5 _ => rfl
  | cons Digit9.d6 _ => rfl
  | cons Digit9.d7 _ => rfl
  | cons Digit9.d8 _ => rfl
  | cons Digit9.d9 r =>
      congrArg (fun z => PosNat.succ (PosNat.posMul ninePos z)) (valBij9_incBij9 r)

def fromPosNat : PosNat → Bij9
  | PosNat.one    => single Digit9.d1
  | PosNat.succ n => incBij9 (fromPosNat n)

/-- Existence: every positive integer is represented using strictly digits `1`–`9` (no `0` digit). -/
theorem every_posNat_written_without_zero : ∀ n : PosNat, valBij9 (fromPosNat n) = n
  | PosNat.one    => rfl
  | PosNat.succ n =>
      Eq.trans (valBij9_incBij9 (fromPosNat n))
        (congrArg PosNat.succ (every_posNat_written_without_zero n))

private theorem ten_le_nine_mul_succ_plus_digit (d : Digit9) (q : Nat) :
    10 ≤ 9 * (q + 1) + d.valNat := by
  have h9 : 9 ≤ 9 * (q + 1) := by
    rw [Nat.mul_succ, Nat.add_comm]
    exact Nat.le_add_right 9 (9 * q)
  exact Nat.add_le_add h9 (Digit9.valNat_pos d)

private theorem nine_step_inj (d₁ d₂ : Digit9) :
    ∀ q₁ q₂ : Nat, 9 * q₁ + d₁.valNat = 9 * q₂ + d₂.valNat → d₁ = d₂ ∧ q₁ = q₂
  | 0, 0, h => by
      rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add] at h
      exact ⟨Digit9.valNat_inj h, rfl⟩
  | 0, q₂ + 1, h => by
      rw [Nat.mul_zero, Nat.zero_add] at h
      have h10 : 10 ≤ d₁.valNat := by
        rw [h]
        exact ten_le_nine_mul_succ_plus_digit d₂ q₂
      exact False.elim (Nat.not_succ_le_self 9 (Nat.le_trans h10 (Digit9.valNat_le_nine d₁)))
  | q₁ + 1, 0, h => by
      rw [Nat.mul_zero, Nat.zero_add] at h
      have h10 : 10 ≤ d₂.valNat := by
        rw [← h]
        exact ten_le_nine_mul_succ_plus_digit d₁ q₁
      exact False.elim (Nat.not_succ_le_self 9 (Nat.le_trans h10 (Digit9.valNat_le_nine d₂)))
  | q₁ + 1, q₂ + 1, h => by
      have h1 : (9 * q₁ + d₁.valNat) + 9 = (9 * q₂ + d₂.valNat) + 9 := by
        calc (9 * q₁ + d₁.valNat) + 9
            = 9 * q₁ + (d₁.valNat + 9) := Nat.add_assoc _ _ _
          _ = 9 * q₁ + (9 + d₁.valNat) := by rw [Nat.add_comm d₁.valNat 9]
          _ = (9 * q₁ + 9) + d₁.valNat := (Nat.add_assoc _ _ _).symm
          _ = 9 * (q₁ + 1) + d₁.valNat := by rw [← Nat.mul_succ]
          _ = 9 * (q₂ + 1) + d₂.valNat := h
          _ = (9 * q₂ + 9) + d₂.valNat := by rw [Nat.mul_succ]
          _ = 9 * q₂ + (9 + d₂.valNat) := Nat.add_assoc _ _ _
          _ = 9 * q₂ + (d₂.valNat + 9) := by rw [Nat.add_comm 9 d₂.valNat]
          _ = (9 * q₂ + d₂.valNat) + 9 := (Nat.add_assoc _ _ _).symm
      have hstep := nine_step_inj d₁ d₂ q₁ q₂ (nat_add_right_cancel h1)
      exact ⟨hstep.1, congrArg Nat.succ hstep.2⟩

private theorem ten_le_cons_toNat (d : Digit9) (r : Bij9) :
    10 ≤ (valBij9 (cons d r)).toNat := by
  have hval : (valBij9 (cons d r)).toNat = 9 * (valBij9 r).toNat + d.valNat := by
    change (PosNat.posAdd (PosNat.posMul ninePos (valBij9 r)) (Digit9.valPos d)).toNat = _
    rw [PosNat.toNat_add, PosNat.toNat_mul, Digit9.toNat_valPos]
    rfl
  rw [hval]
  cases hr : (valBij9 r).toNat with
  | zero => exact False.elim (PosNat.toNat_ne_zero (valBij9 r) hr)
  | succ q => exact ten_le_nine_mul_succ_plus_digit d q

/-- Uniqueness: zero-free bijective base-9 representation is injective. -/
theorem valBij9_injective : ∀ s₁ s₂ : Bij9, valBij9 s₁ = valBij9 s₂ → s₁ = s₂
  | single d₁, single d₂, h => by
      have hn : d₁.valNat = d₂.valNat := by
        rw [← Digit9.toNat_valPos d₁, ← Digit9.toNat_valPos d₂]
        exact congrArg PosNat.toNat h
      exact congrArg single (Digit9.valNat_inj hn)
  | single d₁, cons d₂ r₂, h => by
      have h10 : 10 ≤ d₁.valNat := by
        have ht : (valBij9 (cons d₂ r₂)).toNat = d₁.valNat := by
          rw [← Digit9.toNat_valPos d₁]
          exact (congrArg PosNat.toNat h).symm
        rw [← ht]
        exact ten_le_cons_toNat d₂ r₂
      exact False.elim (Nat.not_succ_le_self 9 (Nat.le_trans h10 (Digit9.valNat_le_nine d₁)))
  | cons d₁ r₁, single d₂, h => by
      have h10 : 10 ≤ d₂.valNat := by
        have ht : (valBij9 (cons d₁ r₁)).toNat = d₂.valNat := by
          rw [← Digit9.toNat_valPos d₂]
          exact congrArg PosNat.toNat h
        rw [← ht]
        exact ten_le_cons_toNat d₁ r₁
      exact False.elim (Nat.not_succ_le_self 9 (Nat.le_trans h10 (Digit9.valNat_le_nine d₂)))
  | cons d₁ r₁, cons d₂ r₂, h => by
      have ht : 9 * (valBij9 r₁).toNat + d₁.valNat = 9 * (valBij9 r₂).toNat + d₂.valNat := by
        have hraw := congrArg PosNat.toNat h
        change (PosNat.posAdd (PosNat.posMul ninePos (valBij9 r₁)) (Digit9.valPos d₁)).toNat =
               (PosNat.posAdd (PosNat.posMul ninePos (valBij9 r₂)) (Digit9.valPos d₂)).toNat at hraw
        rw [PosNat.toNat_add, PosNat.toNat_mul, Digit9.toNat_valPos,
            PosNat.toNat_add, PosNat.toNat_mul, Digit9.toNat_valPos] at hraw
        exact hraw
      have hpair := nine_step_inj d₁ d₂ (valBij9 r₁).toNat (valBij9 r₂).toNat ht
      have hr : r₁ = r₂ :=
        valBij9_injective r₁ r₂ (PosNat.toNat_injective (valBij9 r₁) (valBij9 r₂) hpair.2)
      rw [hpair.1, hr]

/-- Exact bijection between `PosNat` and zero-free `1`–`9` strings (`Bij9`). -/
theorem fromPosNat_valBij9 (s : Bij9) : fromPosNat (valBij9 s) = s :=
  valBij9_injective (fromPosNat (valBij9 s)) s (every_posNat_written_without_zero (valBij9 s))

end Bij9
/-! ## Section 2: Minimal Decoupled Algebraic Hierarchy & Operational Correspondence -/

/-- Layer 2A: Minimal additive-cancellative distributive semiring.
    Assumes neither `mul_assoc`, `mul_comm`, nor `1 ≠ 0`. -/
structure AddCancelSemiring (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_left_cancel : ∀ a b c, add a b = add a c → b = c
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

namespace AddCancelSemiring

theorem zero_add {R : Type u} (S : AddCancelSemiring R) (a : R) : S.add S.zero a = a := by
  rw [S.add_comm, S.add_zero]

/-- Embedding of zero-free `PosNat` into any `AddCancelSemiring`. -/
def embedPos {R : Type u} (S : AddCancelSemiring R) : PosNat → R
  | PosNat.one    => S.one
  | PosNat.succ n => S.add (embedPos S n) S.one

theorem embedPos_add {R : Type u} (S : AddCancelSemiring R) (a : PosNat) :
    ∀ b : PosNat, embedPos S (PosNat.posAdd a b) = S.add (embedPos S a) (embedPos S b)
  | PosNat.one    => rfl
  | PosNat.succ b => by
      change S.add (embedPos S (PosNat.posAdd a b)) S.one =
             S.add (embedPos S a) (S.add (embedPos S b) S.one)
      rw [embedPos_add S a b, S.add_assoc]

theorem embedPos_mul {R : Type u} (S : AddCancelSemiring R) (a : PosNat) :
    ∀ b : PosNat, embedPos S (PosNat.posMul a b) = S.mul (embedPos S a) (embedPos S b)
  | PosNat.one    => (S.mul_one (embedPos S a)).symm
  | PosNat.succ b => by
      change embedPos S (PosNat.posAdd (PosNat.posMul a b) a) =
             S.mul (embedPos S a) (S.add (embedPos S b) S.one)
      rw [embedPos_add, embedPos_mul S a b, S.left_distrib, S.mul_one]

/-- Erasability correspondence: adjoining placeholder `0` changes no positive sum (`0 + 1 + 1 = 1 + 1`). -/
theorem zero_erasable_correspondence {R : Type u} (S : AddCancelSemiring R) (p : PosNat) :
    S.add S.zero (embedPos S p) = embedPos S p ∧
    S.add (embedPos S p) S.zero = embedPos S p ∧
    S.add S.zero (S.add S.one S.one) = S.add S.one S.one :=
  ⟨zero_add S _, S.add_zero _, zero_add S _⟩

/-- Level-agnostic Promotion of Invariance (`0+0=0 ⇒ a*0=0`, `1*1=1 ⇒ 1^a=1`). -/
theorem promotion_of_invariance {X : Type u} (op1 op2 : X → X → X) (e : X)
    (h_id : ∀ a, op1 a e = a)
    (h_cancel : ∀ a b c, op1 a b = op1 a c → b = c)
    (h_dist : ∀ x a b, op2 x (op1 a b) = op1 (op2 x a) (op2 x b)) :
    ∀ x, op2 x e = e := by
  intro x
  have h1 : op1 (op2 x e) (op2 x e) = op1 (op2 x e) e := by
    calc op1 (op2 x e) (op2 x e)
        = op2 x (op1 e e) := (h_dist x e e).symm
      _ = op2 x e := by rw [h_id e]
      _ = op1 (op2 x e) e := (h_id (op2 x e)).symm
  exact h_cancel (op2 x e) (op2 x e) e h1

/-- No-Change Identity: `a + z = a ↔ z = 0`. -/
theorem no_change_iff_zero {R : Type u} (S : AddCancelSemiring R) (a z : R) :
    S.add a z = a ↔ z = S.zero := by
  constructor
  · intro h
    apply S.add_left_cancel a
    rw [h, S.add_zero]
  · intro h
    rw [h, S.add_zero]

/-- `a * 0 = 0` forced strictly by `0 + 0 = 0`, cancellation, and distributivity. -/
theorem mul_zero_forced {R : Type u} (S : AddCancelSemiring R) (a : R) :
    S.mul a S.zero = S.zero :=
  promotion_of_invariance S.add S.mul S.zero S.add_zero S.add_left_cancel S.left_distrib a

/-- `0 * a = 0` forced strictly by `0 + 0 = 0`, cancellation, and distributivity. -/
theorem zero_mul_forced {R : Type u} (S : AddCancelSemiring R) (a : R) :
    S.mul S.zero a = S.zero := by
  have h : S.add (S.mul S.zero a) (S.mul S.zero a) = S.mul S.zero a := by
    calc S.add (S.mul S.zero a) (S.mul S.zero a)
        = S.mul (S.add S.zero S.zero) a := (S.right_distrib S.zero S.zero a).symm
      _ = S.mul S.zero a := by rw [S.add_zero]
  exact (no_change_iff_zero S (S.mul S.zero a) (S.mul S.zero a)).mp h

/-- Unique Universal Multiplicative Invariant: `(∀ a, x * a = x) ↔ x = 0`. -/
theorem unique_mul_invariant {R : Type u} (S : AddCancelSemiring R) (x : R) :
    (∀ a, S.mul x a = x) ↔ x = S.zero := by
  constructor
  · intro h
    have h0 := h S.zero
    rw [mul_zero_forced] at h0
    exact h0.symm
  · intro h a
    rw [h, zero_mul_forced]

/-- Operational Infinity Collapse (1): `ω + ω = ω ↔ ω = 0`. -/
theorem self_add_collapse {R : Type u} (S : AddCancelSemiring R) (ω : R) :
    S.add ω ω = ω ↔ ω = S.zero :=
  no_change_iff_zero S ω ω

/-- Operational Infinity Collapse (2): `(1 + 1) * ω = ω ↔ ω = 0`. -/
theorem double_collapse {R : Type u} (S : AddCancelSemiring R) (ω : R) :
    S.mul (S.add S.one S.one) ω = ω ↔ ω = S.zero := by
  rw [S.right_distrib, S.one_mul]
  exact no_change_iff_zero S ω ω

/-- Operational Infinity Collapse (3): `ω + 1 = ω` collapses every element to `0`. -/
theorem add_one_collapse {R : Type u} (S : AddCancelSemiring R) (ω : R)
    (h : S.add ω S.one = ω) : ∀ x, x = S.zero := by
  have h10 : S.one = S.zero := (no_change_iff_zero S ω S.one).mp h
  intro x
  calc x = S.mul x S.one := (S.mul_one x).symm
    _ = S.mul x S.zero := by rw [h10]
    _ = S.zero := mul_zero_forced S x

/-- Operational Infinity Collapse (4): `0 * ω = 1` collapses every element to `0`. -/
theorem zero_inv_collapse {R : Type u} (S : AddCancelSemiring R) (ω : R)
    (h : S.mul S.zero ω = S.one) : ∀ x, x = S.zero := by
  have h10 : S.one = S.zero := by rw [← h, zero_mul_forced]
  intro x
  calc x = S.mul x S.one := (S.mul_one x).symm
    _ = S.mul x S.zero := by rw [h10]
    _ = S.zero := mul_zero_forced S x

/-- Division-by-0 Split (Horizon & Null): reversing `0 * c = a` yields no solution (`a ≠ 0`)
    or every solution (`a = 0`), never an infinite value. -/
theorem div_by_zero_split {R : Type u} (S : AddCancelSemiring R) :
    (∀ a, a ≠ S.zero → ∀ c, S.mul S.zero c ≠ a) ∧ (∀ c, S.mul S.zero c = S.zero) := by
  constructor
  · intro a ha c hc
    rw [zero_mul_forced] at hc
    exact ha hc.symm
  · exact zero_mul_forced S

/-- Named predicate: multiplication possesses a natural singularity (non-injective or unsolvable). -/
def HasMulSingularity {R : Type u} (S : AddCancelSemiring R) : Prop :=
  (∃ b c₁ c₂, c₁ ≠ c₂ ∧ S.mul b c₁ = S.mul b c₂) ∨ (∃ b a, ∀ c, S.mul b c ≠ a)

/-- Named predicate: `0` itself is a natural singularity of multiplication. -/
def ZeroIsSingularity {R : Type u} (S : AddCancelSemiring R) : Prop :=
  (∀ a, a ≠ S.zero → ∀ c, S.mul S.zero c ≠ a) ∧
  (∃ a, ∀ c, S.mul S.zero c ≠ a) ∧
  (∃ c₁ c₂, c₁ ≠ c₂ ∧ S.mul S.zero c₁ = S.mul S.zero c₂)

theorem one_add_one_ne_one_iff_one_ne_zero {R : Type u} (S : AddCancelSemiring R) :
    S.add S.one S.one ≠ S.one ↔ S.one ≠ S.zero := by
  constructor
  · intro h h10; exact h ((no_change_iff_zero S S.one S.one).mpr h10)
  · intro h h11; exact h ((no_change_iff_zero S S.one S.one).mp h11)

theorem zero_is_singularity_iff_one_ne_zero {R : Type u} (S : AddCancelSemiring R) :
    ZeroIsSingularity S ↔ S.one ≠ S.zero := by
  constructor
  · intro h h10
    have hall : ∀ x, x = S.zero := fun x => by
      calc x = S.mul x S.one := (S.mul_one x).symm
        _ = S.mul x S.zero := by rw [h10]
        _ = S.zero := mul_zero_forced S x
    cases h.2.2 with
    | intro c₁ hc₁ =>
      cases hc₁ with
      | intro c₂ hc₂ => exact hc₂.1 ((hall c₁).trans (hall c₂).symm)
  · intro h10
    refine ⟨(div_by_zero_split S).1, ⟨S.one, (div_by_zero_split S).1 S.one h10⟩,
            ⟨S.one, S.zero, h10, ?_⟩⟩
    rw [zero_mul_forced, zero_mul_forced]

theorem has_mul_singularity_iff_one_ne_zero {R : Type u} (S : AddCancelSemiring R) :
    HasMulSingularity S ↔ S.one ≠ S.zero := by
  constructor
  · intro h h10
    have hall : ∀ x, x = S.zero := fun x => by
      calc x = S.mul x S.one := (S.mul_one x).symm
        _ = S.mul x S.zero := by rw [h10]
        _ = S.zero := mul_zero_forced S x
    cases h with
    | inl h1 =>
      cases h1 with
      | intro _ hb =>
        cases hb with
        | intro c₁ hc₁ =>
          cases hc₁ with
          | intro c₂ hc₂ => exact hc₂.1 ((hall c₁).trans (hall c₂).symm)
    | inr h2 =>
      cases h2 with
      | intro b hb =>
        cases hb with
        | intro a hns =>
          have hb0 : S.mul b S.zero = a := by rw [mul_zero_forced, hall a]
          exact hns S.zero hb0
  · intro h10
    exact Or.inr ⟨S.zero, S.one, (div_by_zero_split S).1 S.one h10⟩

theorem no_add_one_absorb_iff_one_ne_zero {R : Type u} (S : AddCancelSemiring R) :
    (∀ ω, S.add ω S.one ≠ ω) ↔ S.one ≠ S.zero := by
  constructor
  · intro h; exact (one_add_one_ne_one_iff_one_ne_zero S).mp (h S.one)
  · intro h10 ω hω; exact h10 ((no_change_iff_zero S ω S.one).mp hω)

theorem no_zero_inv_iff_one_ne_zero {R : Type u} (S : AddCancelSemiring R) :
    (∀ ω, S.mul S.zero ω ≠ S.one) ↔ S.one ≠ S.zero := by
  constructor
  · intro h h10; exact h S.zero (by rw [zero_mul_forced, h10])
  · intro h10 ω hω; exact h10 (by rw [← hω, zero_mul_forced])

/-- Two-channel state tracking value alongside completed step count. -/
structure StepState (R : Type u) where
  val : R
  steps : Nat

def mulStep {R : Type u} (S : AddCancelSemiring R) (m : R) (st : StepState R) : StepState R :=
  ⟨S.mul st.val m, st.steps + 1⟩

def runMulChain {R : Type u} (S : AddCancelSemiring R) : List R → StepState R → StepState R
  | [],      st => st
  | m :: ms, st => runMulChain S ms (mulStep S m st)

/-- Value vs. Step-Count persistence: starting at `0`, value remains fixed at `0`
    while completed step count advances strictly by `+1` at every step. -/
theorem time_persists_inside_zero {R : Type u} (S : AddCancelSemiring R) (ms : List R) :
    ∀ k : Nat, runMulChain S ms ⟨S.zero, k⟩ = ⟨S.zero, k + ms.length⟩ := by
  induction ms with
  | nil =>
    intro k
    change StepState.mk S.zero k = StepState.mk S.zero (k + 0)
    rw [Nat.add_zero]
  | cons m rest ih =>
    intro k
    change runMulChain S rest ⟨S.mul S.zero m, k + 1⟩ = ⟨S.zero, k + (rest.length + 1)⟩
    rw [zero_mul_forced S m, ih (k + 1)]
    have hlen : (k + 1) + rest.length = k + (rest.length + 1) := by
      calc (k + 1) + rest.length
          = k + (1 + rest.length) := Nat.add_assoc k 1 rest.length
        _ = k + (rest.length + 1) := by rw [Nat.add_comm 1 rest.length]
    rw [hlen]

end AddCancelSemiring

/-- Layer 2B: Associative additive-cancellative semiring (adds `mul_assoc` for powers/chains). -/
structure AssocSemiring (R : Type u) extends AddCancelSemiring R where
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

namespace AssocSemiring

/-- Right-recursive power `b^0 = 1`, `b^(d+1) = b^d * b`. -/
def powR {R : Type u} (A : AssocSemiring R) (b : R) : Nat → R
  | 0     => A.one
  | d + 1 => A.mul (powR A b d) b

/-- Left-recursive power `b^0 = 1`, `b^(d+1) = b * b^d`. -/
def powL {R : Type u} (A : AssocSemiring R) (b : R) : Nat → R
  | 0     => A.one
  | d + 1 => A.mul b (powL A b d)

private theorem powL_mul_base {R : Type u} (A : AssocSemiring R) (b : R) :
    ∀ d : Nat, A.mul (powL A b d) b = A.mul b (powL A b d)
  | 0 => by
      change A.mul A.one b = A.mul b A.one
      rw [A.one_mul, A.mul_one]
  | d + 1 => by
      change A.mul (A.mul b (powL A b d)) b = A.mul b (A.mul b (powL A b d))
      rw [A.mul_assoc, powL_mul_base A b d]

theorem powR_eq_powL {R : Type u} (A : AssocSemiring R) (b : R) :
    ∀ d : Nat, powR A b d = powL A b d
  | 0 => rfl
  | d + 1 => by
      change A.mul (powR A b d) b = A.mul b (powL A b d)
      rw [powR_eq_powL A b d]
      exact powL_mul_base A b d

theorem powR_add {R : Type u} (A : AssocSemiring R) (b : R) (d₁ : Nat) :
    ∀ d₂ : Nat, powR A b (d₁ + d₂) = A.mul (powR A b d₁) (powR A b d₂)
  | 0 => by
      rw [Nat.add_zero]
      exact (A.mul_one (powR A b d₁)).symm
  | d₂ + 1 => by
      change A.mul (powR A b (d₁ + d₂)) b = A.mul (powR A b d₁) (A.mul (powR A b d₂) b)
      rw [powR_add A b d₁ d₂, A.mul_assoc]

theorem powR_zero_pos {R : Type u} (A : AssocSemiring R) (d : Nat) :
    powR A A.zero (d + 1) = A.zero :=
  AddCancelSemiring.mul_zero_forced A.toAddCancelSemiring (powR A A.zero d)

theorem powR_one {R : Type u} (A : AssocSemiring R) : ∀ d : Nat, powR A A.one d = A.one
  | 0     => rfl
  | d + 1 => by
      change A.mul (powR A A.one d) A.one = A.one
      rw [powR_one A d, A.mul_one]

/-- Reciprocal unity conservation across all finite subdivision stages `k` (no `mul_comm` required). -/
theorem recip_conservation {R : Type u} (A : AssocSemiring R) (b r : R)
    (hrb : A.mul r b = A.one) :
    ∀ k : Nat, A.mul (powR A r k) (powL A b k) = A.one
  | 0 => A.mul_one A.one
  | k + 1 => by
      change A.mul (A.mul (powR A r k) r) (A.mul b (powL A b k)) = A.one
      calc A.mul (A.mul (powR A r k) r) (A.mul b (powL A b k))
          = A.mul (powR A r k) (A.mul r (A.mul b (powL A b k))) := A.mul_assoc _ _ _
        _ = A.mul (powR A r k) (A.mul (A.mul r b) (powL A b k)) := by
              rw [← A.mul_assoc r b (powL A b k)]
        _ = A.mul (powR A r k) (A.mul A.one (powL A b k)) := by rw [hrb]
        _ = A.mul (powR A r k) (powL A b k) := by rw [A.one_mul]
        _ = A.one := recip_conservation A b r hrb k

theorem powR_recip_conservation {R : Type u} (A : AssocSemiring R) (b r : R)
    (hrb : A.mul r b = A.one) (k : Nat) :
    A.mul (powR A r k) (powR A b k) = A.one := by
  rw [powR_eq_powL A b k]
  exact recip_conservation A b r hrb k

/-- Named predicate: repeated reciprocal subdivision from `1` never reaches `0`. -/
def RecipSubdivNonzero {R : Type u} (A : AssocSemiring R) : Prop :=
  ∀ b r, A.mul r b = A.one → ∀ k : Nat, powR A r k ≠ A.zero

theorem recip_subdiv_nonzero_iff_one_ne_zero {R : Type u} (A : AssocSemiring R) :
    RecipSubdivNonzero A ↔ A.one ≠ A.zero := by
  constructor
  · intro h; exact h A.one A.one (A.mul_one A.one) 0
  · intro h10 b r hrb k hk
    have hcons := recip_conservation A b r hrb k
    rw [hk, AddCancelSemiring.zero_mul_forced A.toAddCancelSemiring] at hcons
    exact h10 hcons.symm

/-- Clean 7-Way Nonnegative Equivalence Lock (zero `let`-bindings, zero `1 ≠ 0` assumption). -/
theorem nonnegative_seven_way_lock {R : Type u} (A : AssocSemiring R) :
    (A.add A.one A.one ≠ A.one ↔ A.one ≠ A.zero) ∧
    (AddCancelSemiring.HasMulSingularity A.toAddCancelSemiring ↔ A.one ≠ A.zero) ∧
    (AddCancelSemiring.ZeroIsSingularity A.toAddCancelSemiring ↔ A.one ≠ A.zero) ∧
    ((∀ ω, A.add ω A.one ≠ ω) ↔ A.one ≠ A.zero) ∧
    ((∀ ω, A.mul A.zero ω ≠ A.one) ↔ A.one ≠ A.zero) ∧
    (RecipSubdivNonzero A ↔ A.one ≠ A.zero) :=
  ⟨AddCancelSemiring.one_add_one_ne_one_iff_one_ne_zero A.toAddCancelSemiring,
   AddCancelSemiring.has_mul_singularity_iff_one_ne_zero A.toAddCancelSemiring,
   AddCancelSemiring.zero_is_singularity_iff_one_ne_zero A.toAddCancelSemiring,
   AddCancelSemiring.no_add_one_absorb_iff_one_ne_zero A.toAddCancelSemiring,
   AddCancelSemiring.no_zero_inv_iff_one_ne_zero A.toAddCancelSemiring,
   recip_subdiv_nonzero_iff_one_ne_zero A⟩

end AssocSemiring

/-- Layer 2C: Minimal signed ring. Derives `add_left_cancel` from `add_neg` (zero redundant axioms)
    and assumes neither `mul_comm` nor `no_zero_divisors`. -/
structure SignedRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

namespace SignedRing

theorem zero_add {R : Type u} (G : SignedRing R) (a : R) : G.add G.zero a = a := by
  rw [G.add_comm, G.add_zero]

theorem neg_add_self {R : Type u} (G : SignedRing R) (a : R) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

/-- Additive cancellation derived constructively from additive inverses. -/
theorem add_left_cancel {R : Type u} (G : SignedRing R) (a b c : R)
    (h : G.add a b = G.add a c) : b = c := by
  calc b = G.add G.zero b := (zero_add G b).symm
    _ = G.add (G.add (G.neg a) a) b := by rw [neg_add_self G a]
    _ = G.add (G.neg a) (G.add a b) := G.add_assoc (G.neg a) a b
    _ = G.add (G.neg a) (G.add a c) := by rw [h]
    _ = G.add (G.add (G.neg a) a) c := (G.add_assoc (G.neg a) a c).symm
    _ = G.add G.zero c := by rw [neg_add_self G a]
    _ = c := zero_add G c

def toAddCancelSemiring {R : Type u} (G : SignedRing R) : AddCancelSemiring R where
  zero := G.zero
  one := G.one
  add := G.add
  mul := G.mul
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  add_zero := G.add_zero
  add_left_cancel := add_left_cancel G
  one_mul := G.one_mul
  mul_one := G.mul_one
  left_distrib := G.left_distrib
  right_distrib := G.right_distrib

def toAssocSemiring {R : Type u} (G : SignedRing R) : AssocSemiring R where
  toAddCancelSemiring := toAddCancelSemiring G
  mul_assoc := G.mul_assoc

theorem mul_zero_forced {R : Type u} (G : SignedRing R) (a : R) :
    G.mul a G.zero = G.zero :=
  AddCancelSemiring.mul_zero_forced (toAddCancelSemiring G) a

theorem zero_mul_forced {R : Type u} (G : SignedRing R) (a : R) :
    G.mul G.zero a = G.zero :=
  AddCancelSemiring.zero_mul_forced (toAddCancelSemiring G) a

def sub {R : Type u} (G : SignedRing R) (a b : R) : R := G.add a (G.neg b)

theorem neg_zero {R : Type u} (G : SignedRing R) : G.neg G.zero = G.zero := by
  apply add_left_cancel G G.zero
  rw [G.add_neg, G.add_zero]

theorem sub_self {R : Type u} (G : SignedRing R) (a : R) : G.sub a a = G.zero :=
  G.add_neg a

theorem sub_eq_zero_iff {R : Type u} (G : SignedRing R) (a b : R) :
    G.sub a b = G.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : G.add (G.neg b) a = G.add (G.neg b) b := by
      rw [G.add_comm (G.neg b) a, G.add_comm (G.neg b) b, G.add_neg]
      exact h
    exact add_left_cancel G (G.neg b) a b h1
  · intro h
    rw [h]
    exact G.add_neg b

theorem mul_neg {R : Type u} (G : SignedRing R) (a b : R) :
    G.mul a (G.neg b) = G.neg (G.mul a b) := by
  apply add_left_cancel G (G.mul a b)
  calc G.add (G.mul a b) (G.mul a (G.neg b))
      = G.mul a (G.add b (G.neg b)) := (G.left_distrib a b (G.neg b)).symm
    _ = G.mul a G.zero := by rw [G.add_neg]
    _ = G.zero := mul_zero_forced G a
    _ = G.add (G.mul a b) (G.neg (G.mul a b)) := (G.add_neg _).symm

theorem neg_add {R : Type u} (G : SignedRing R) (u v : R) :
    G.neg (G.add u v) = G.add (G.neg u) (G.neg v) := by
  apply add_left_cancel G (G.add u v)
  rw [G.add_neg]
  calc G.zero
      = G.add G.zero G.zero := (G.add_zero G.zero).symm
    _ = G.add (G.add u (G.neg u)) (G.add v (G.neg v)) := by rw [G.add_neg u, G.add_neg v]
    _ = G.add u (G.add (G.neg u) (G.add v (G.neg v))) := G.add_assoc _ _ _
    _ = G.add u (G.add (G.add (G.neg u) v) (G.neg v)) := by rw [← G.add_assoc (G.neg u) v (G.neg v)]
    _ = G.add u (G.add (G.add v (G.neg u)) (G.neg v)) := by rw [G.add_comm (G.neg u) v]
    _ = G.add u (G.add v (G.add (G.neg u) (G.neg v))) := by rw [G.add_assoc v (G.neg u) (G.neg v)]
    _ = G.add (G.add u v) (G.add (G.neg u) (G.neg v)) := (G.add_assoc u v _).symm

/-- Signed opposition threshold (requires neither `mul_comm` nor `no_zero_divisors`). -/
theorem one_add_one_ne_zero_implies_one_ne_zero {R : Type u} (G : SignedRing R)
    (h2 : G.add G.one G.one ≠ G.zero) : G.one ≠ G.zero := by
  intro h1
  rw [h1, G.add_zero] at h2
  exact h2 rfl

/-- Exact equivalence: `1 + 1 ≠ 0 ↔ +1 ≠ -1` (requires neither `mul_comm` nor `no_zero_divisors`). -/
theorem one_add_one_ne_zero_iff_one_ne_neg_one {R : Type u} (G : SignedRing R) :
    G.add G.one G.one ≠ G.zero ↔ G.one ≠ G.neg G.one := by
  constructor
  · intro h2 hpn
    have h0 : G.add G.one G.one = G.zero := by
      calc G.add G.one G.one = G.add G.one (G.neg G.one) := by rw [← hpn]
        _ = G.zero := G.add_neg G.one
    exact h2 h0
  · intro hpn h2
    apply hpn
    apply add_left_cancel G G.one
    rw [h2, G.add_neg]

end SignedRing

/-- Layer 2D: Commutative signed integral domain (adds `mul_comm` and `no_zero_divisors`). -/
structure SignedDomain (R : Type u) extends SignedRing R where
  mul_comm : ∀ a b, mul a b = mul b a
  no_zero_divisors : ∀ a b, mul a b = zero → a = zero ∨ b = zero

namespace SignedDomain

def toAddCancelSemiring {R : Type u} (D : SignedDomain R) : AddCancelSemiring R :=
  SignedRing.toAddCancelSemiring D.toSignedRing

def toAssocSemiring {R : Type u} (D : SignedDomain R) : AssocSemiring R :=
  SignedRing.toAssocSemiring D.toSignedRing

def sub {R : Type u} (D : SignedDomain R) (a b : R) : R :=
  SignedRing.sub D.toSignedRing a b

/-- Signed Equivalence Lock: `1 + 1 ≠ 0` is strictly equivalent to `0` being the unique signless anchor. -/
theorem one_add_one_ne_zero_iff_unique_signless_zero {R : Type u} (D : SignedDomain R) :
    D.add D.one D.one ≠ D.zero ↔ (∃ x, x ≠ D.neg x) ∧ (∀ x, x = D.neg x ↔ x = D.zero) := by
  constructor
  · intro h2
    refine ⟨⟨D.one, (SignedRing.one_add_one_ne_zero_iff_one_ne_neg_one D.toSignedRing).mp h2⟩, ?_⟩
    intro x
    constructor
    · intro hx
      have h2x : D.mul (D.add D.one D.one) x = D.zero := by
        calc D.mul (D.add D.one D.one) x
            = D.add (D.mul D.one x) (D.mul D.one x) := D.right_distrib D.one D.one x
          _ = D.add x x := by rw [D.one_mul]
          _ = D.add x (D.neg x) := by rw [← hx]
          _ = D.zero := D.add_neg x
      cases D.no_zero_divisors (D.add D.one D.one) x h2x with
      | inl hc => exact False.elim (h2 hc)
      | inr hx0 => exact hx0
    · intro hx0
      rw [hx0, SignedRing.neg_zero]
  · intro h h2
    cases h.1 with
    | intro x hxn =>
      apply hxn
      apply SignedRing.add_left_cancel D.toSignedRing x
      calc D.add x x
          = D.add (D.mul D.one x) (D.mul D.one x) := by rw [D.one_mul]
        _ = D.mul (D.add D.one D.one) x := (D.right_distrib D.one D.one x).symm
        _ = D.mul D.zero x := by rw [h2]
        _ = D.zero := SignedRing.zero_mul_forced D.toSignedRing x
        _ = D.add x (D.neg x) := (D.add_neg x).symm

/-- Order Gap: `b * (x + a) - (b * x + a) = a * (b - 1)`, independent of starting state `x`. -/
theorem order_gap {R : Type u} (D : SignedDomain R) (x a b : R) :
    D.sub (D.mul b (D.add x a)) (D.add (D.mul b x) a) = D.mul a (D.sub b D.one) := by
  calc D.sub (D.mul b (D.add x a)) (D.add (D.mul b x) a)
      = D.add (D.add (D.mul b x) (D.mul b a)) (D.add (D.neg (D.mul b x)) (D.neg a)) := by
          rw [sub, SignedRing.sub, D.left_distrib, SignedRing.neg_add]
    _ = D.add (D.mul b x) (D.add (D.mul b a) (D.add (D.neg (D.mul b x)) (D.neg a))) :=
          D.add_assoc _ _ _
    _ = D.add (D.mul b x) (D.add (D.add (D.mul b a) (D.neg (D.mul b x))) (D.neg a)) := by
          rw [← D.add_assoc (D.mul b a) (D.neg (D.mul b x)) (D.neg a)]
    _ = D.add (D.mul b x) (D.add (D.add (D.neg (D.mul b x)) (D.mul b a)) (D.neg a)) := by
          rw [D.add_comm (D.mul b a) (D.neg (D.mul b x))]
    _ = D.add (D.mul b x) (D.add (D.neg (D.mul b x)) (D.add (D.mul b a) (D.neg a))) := by
          rw [D.add_assoc (D.neg (D.mul b x)) (D.mul b a) (D.neg a)]
    _ = D.add (D.add (D.mul b x) (D.neg (D.mul b x))) (D.add (D.mul b a) (D.neg a)) :=
          (D.add_assoc _ _ _).symm
    _ = D.add D.zero (D.add (D.mul b a) (D.neg a)) := by rw [D.add_neg]
    _ = D.add (D.mul b a) (D.neg a) := SignedRing.zero_add D.toSignedRing _
    _ = D.add (D.mul a b) (D.mul a (D.neg D.one)) := by
          rw [D.mul_comm b a, SignedRing.mul_neg D.toSignedRing a D.one, D.mul_one]
    _ = D.mul a (D.sub b D.one) := (D.left_distrib a b (D.neg D.one)).symm

/-- Order-blindness isolates `{0, 1}` exclusively: `a * (b - 1) = 0 ↔ a = 0 ∨ b = 1`. -/
theorem order_gap_zero_iff {R : Type u} (D : SignedDomain R) (a b : R) :
    D.mul a (D.sub b D.one) = D.zero ↔ a = D.zero ∨ b = D.one := by
  constructor
  · intro h
    cases D.no_zero_divisors a (D.sub b D.one) h with
    | inl ha => exact Or.inl ha
    | inr hb => exact Or.inr ((SignedRing.sub_eq_zero_iff D.toSignedRing b D.one).mp hb)
  · intro h
    cases h with
    | inl ha =>
      rw [ha]
      exact SignedRing.zero_mul_forced D.toSignedRing _
    | inr hb =>
      rw [hb, sub, SignedRing.sub_self]
      exact SignedRing.mul_zero_forced D.toSignedRing _

end SignedDomain
/-! ## Section 3: Independent Dimensional-Measure Correspondence & `0^0` Dichotomy -/

/-- An independent uniform `d`-dimensional measure:
    `meas 1 b = b` (1D extent) and orthogonal product scaling `meas (d₁ + d₂) b = meas d₁ b * meas d₂ b`. -/
structure DimMeasure {R : Type u} (D : SignedDomain R) where
  meas : Nat → R → R
  meas_one : ∀ b, meas 1 b = b
  meas_add_dim : ∀ d₁ d₂ b, meas (d₁ + d₂) b = D.mul (meas d₁ b) (meas d₂ b)

namespace DimMeasure

/-- Every positive-dimensional measure is forced to equal algebraic exponentiation `b^(d+1)`. -/
theorem meas_eq_pow_pos {R : Type u} {D : SignedDomain R} (M : DimMeasure D) :
    ∀ (d : Nat) (b : R), M.meas (d + 1) b = AssocSemiring.powR D.toAssocSemiring b (d + 1)
  | 0, b => by
      change M.meas 1 b = D.mul D.one b
      rw [M.meas_one, D.one_mul]
  | d + 1, b => by
      calc M.meas ((d + 1) + 1) b
          = D.mul (M.meas (d + 1) b) (M.meas 1 b) := M.meas_add_dim (d + 1) 1 b
        _ = D.mul (AssocSemiring.powR D.toAssocSemiring b (d + 1)) b := by
              rw [meas_eq_pow_pos M d b, M.meas_one]

/-- Zero extent forces `0` measure in every positive dimension `d ≥ 1`. -/
theorem meas_zero_extent {R : Type u} {D : SignedDomain R} (M : DimMeasure D) (d : Nat) :
    M.meas (d + 1) D.zero = D.zero := by
  rw [meas_eq_pow_pos]
  exact AssocSemiring.powR_zero_pos D.toAssocSemiring d

/-- Unit extent remains `1` in every positive dimension `d ≥ 1`. -/
theorem meas_unit_extent {R : Type u} {D : SignedDomain R} (M : DimMeasure D) (d : Nat) :
    M.meas (d + 1) D.one = D.one := by
  rw [meas_eq_pow_pos]
  exact AssocSemiring.powR_one D.toAssocSemiring (d + 1)

/-- Dropping to `0`D is idempotent: `V₀(b) * V₀(b) = V₀(b)`. -/
theorem meas_zero_dim_idempotent {R : Type u} {D : SignedDomain R} (M : DimMeasure D) (b : R) :
    D.mul (M.meas 0 b) (M.meas 0 b) = M.meas 0 b :=
  (M.meas_add_dim 0 0 b).symm

/-- Every `0`D measure value lies strictly in `{0, 1}`. -/
theorem meas_zero_dim_dichotomy {R : Type u} {D : SignedDomain R} (M : DimMeasure D) (b : R) :
    M.meas 0 b = D.zero ∨ M.meas 0 b = D.one := by
  have hzero : D.mul (M.meas 0 b) (D.sub (M.meas 0 b) D.one) = D.zero := by
    calc D.mul (M.meas 0 b) (D.sub (M.meas 0 b) D.one)
        = D.add (D.mul (M.meas 0 b) (M.meas 0 b)) (D.mul (M.meas 0 b) (D.neg D.one)) :=
            D.left_distrib (M.meas 0 b) (M.meas 0 b) (D.neg D.one)
      _ = D.add (M.meas 0 b) (D.neg (M.meas 0 b)) := by
            rw [meas_zero_dim_idempotent M b,
                SignedRing.mul_neg D.toSignedRing (M.meas 0 b) D.one,
                D.mul_one]
      _ = D.zero := D.add_neg (M.meas 0 b)
  cases D.no_zero_divisors (M.meas 0 b) (D.sub (M.meas 0 b) D.one) hzero with
  | inl h0 => exact Or.inl h0
  | inr h1 => exact Or.inr ((SignedRing.sub_eq_zero_iff D.toSignedRing (M.meas 0 b) D.one).mp h1)

/-- For every nonzero side `b ≠ 0`, dropping to `0`D uniquely forces `V₀(b) = 1` (one 0D point). -/
theorem meas_zero_dim_nonzero {R : Type u} {D : SignedDomain R} (M : DimMeasure D)
    (b : R) (hb : b ≠ D.zero) : M.meas 0 b = D.one := by
  cases meas_zero_dim_dichotomy M b with
  | inl h0 =>
    have hb0 : b = D.zero := by
      calc b = M.meas 1 b := (M.meas_one b).symm
        _ = M.meas (1 + 0) b := rfl
        _ = D.mul (M.meas 1 b) (M.meas 0 b) := M.meas_add_dim 1 0 b
        _ = D.mul b D.zero := by rw [M.meas_one b, h0]
        _ = D.zero := SignedRing.mul_zero_forced D.toSignedRing b
    exact False.elim (hb hb0)
  | inr h1 => exact h1

/-- The `0^0` seam: at `(d, b) = (0, 0)`, dimensional scaling forces `V₀(0) ∈ {0, 1}`. -/
theorem meas_zero_dim_zero_dichotomy {R : Type u} {D : SignedDomain R} (M : DimMeasure D) :
    M.meas 0 D.zero = D.zero ∨ M.meas 0 D.zero = D.one :=
  meas_zero_dim_dichotomy M D.zero

/-- `d`-Dimensional reciprocal conservation across every finite subdivision stage `k`. -/
theorem meas_recip_conservation {R : Type u} {D : SignedDomain R} (M : DimMeasure D)
    (h10 : D.one ≠ D.zero) (b r : R) (hrb : D.mul r b = D.one) (d k : Nat) :
    D.mul (M.meas (k * (d + 1)) r) (M.meas (k * (d + 1)) b) = D.one ∧
    M.meas (k * (d + 1)) r ≠ D.zero := by
  have hr_ne : r ≠ D.zero := by
    intro hr0
    rw [hr0, SignedRing.zero_mul_forced D.toSignedRing b] at hrb
    exact h10 hrb.symm
  have hb_ne : b ≠ D.zero := by
    intro hb0
    rw [hb0, SignedRing.mul_zero_forced D.toSignedRing r] at hrb
    exact h10 hrb.symm
  cases k with
  | zero =>
    rw [Nat.zero_mul, meas_zero_dim_nonzero M r hr_ne, meas_zero_dim_nonzero M b hb_ne]
    exact ⟨D.mul_one D.one, h10⟩
  | succ k' =>
    have hpos : (k' + 1) * (d + 1) = (k' * (d + 1) + d) + 1 := Nat.succ_mul k' (d + 1)
    rw [hpos, meas_eq_pow_pos, meas_eq_pow_pos]
    have hcons :
        D.mul (AssocSemiring.powR D.toAssocSemiring r ((k' * (d + 1) + d) + 1))
              (AssocSemiring.powR D.toAssocSemiring b ((k' * (d + 1) + d) + 1)) = D.one :=
      AssocSemiring.powR_recip_conservation D.toAssocSemiring b r hrb ((k' * (d + 1) + d) + 1)
    refine ⟨hcons, ?_⟩
    intro hz
    rw [hz, SignedRing.zero_mul_forced D.toSignedRing] at hcons
    exact h10 hcons.symm

/-- Canonical point-count branch (`V₀(0) = 1`) realizing `DimMeasure` on any `SignedDomain`. -/
def pointCountMeasure {R : Type u} (D : SignedDomain R) : DimMeasure D where
  meas d b := AssocSemiring.powR D.toAssocSemiring b d
  meas_one b := D.one_mul b
  meas_add_dim d₁ d₂ b := AssocSemiring.powR_add D.toAssocSemiring b d₁ d₂

theorem pointCountMeasure_zero_zero {R : Type u} (D : SignedDomain R) :
    (pointCountMeasure D).meas 0 D.zero = D.one := rfl

end DimMeasure
/-! ## Section 4: Concrete Models (Non-Vacuity) & Sharpness Counterexamples -/

/-! ### 4.1 Model 1: `Nat0` — Zero-Free `PosNat` With Placeholder `0` Adjoined (`AssocSemiring`) -/

inductive Nat0 : Type where
  | zero : Nat0
  | pos  : PosNat → Nat0

namespace Nat0

def add : Nat0 → Nat0 → Nat0
  | zero,  y     => y
  | x,     zero  => x
  | pos a, pos b => pos (PosNat.posAdd a b)

def mul : Nat0 → Nat0 → Nat0
  | zero,  _     => zero
  | _,     zero  => zero
  | pos a, pos b => pos (PosNat.posMul a b)

def one : Nat0 := pos PosNat.one

theorem add_comm (x y : Nat0) : add x y = add y x := by
  cases x <;> cases y <;> first | rfl | exact congrArg pos (PosNat.posAdd_comm _ _)

theorem add_zero (x : Nat0) : add x zero = x := by
  cases x <;> rfl

theorem add_assoc (x y z : Nat0) : add (add x y) z = add x (add y z) := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact congrArg pos (PosNat.posAdd_assoc _ _ _)

theorem add_left_cancel (a b c : Nat0) (h : add a b = add a c) : b = c := by
  cases a with
  | zero => exact h
  | pos x =>
    cases b with
    | zero =>
      cases c with
      | zero => rfl
      | pos z =>
        exact False.elim (PosNat.no_zero_and_no_add_infinity x z (Nat0.pos.inj h).symm)
    | pos y =>
      cases c with
      | zero =>
        exact False.elim (PosNat.no_zero_and_no_add_infinity x y (Nat0.pos.inj h))
      | pos z =>
        exact congrArg pos (PosNat.posAdd_left_cancel x y z (Nat0.pos.inj h))

theorem one_mul (x : Nat0) : mul one x = x := by
  cases x with
  | zero => rfl
  | pos a => exact congrArg pos (PosNat.posMul_one_left a)

theorem mul_one (x : Nat0) : mul x one = x := by
  cases x <;> rfl

theorem mul_assoc (x y z : Nat0) : mul (mul x y) z = mul x (mul y z) := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact congrArg pos (PosNat.posMul_assoc _ _ _)

theorem left_distrib (x y z : Nat0) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x <;> cases y <;> cases z <;>
    first | rfl | exact congrArg pos (PosNat.posMul_left_distrib _ _ _)

theorem right_distrib (x y z : Nat0) : mul (add x y) z = add (mul x z) (mul y z) := by
  cases x <;> cases y <;> cases z <;>
    first | rfl | exact congrArg pos (PosNat.posMul_right_distrib _ _ _)

/-- Concrete infinite characteristic-zero `AssocSemiring` witness (`PosNat` + placeholder `0`). -/
def assocSemiring : AssocSemiring Nat0 where
  zero := zero
  one := one
  add := add
  mul := mul
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_left_cancel := add_left_cancel
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := left_distrib
  right_distrib := right_distrib
  mul_assoc := mul_assoc

theorem one_ne_zero : assocSemiring.one ≠ assocSemiring.zero := fun h => nomatch h

end Nat0

/-! ### 4.2 Model 2: `ZCore` — Constructive Signed Integers `ℤ` (`SignedDomain`, Zero Axioms) -/

inductive ZCore : Type where
  | zero : ZCore
  | pos  : PosNat → ZCore
  | neg  : PosNat → ZCore

namespace ZCore

def one : ZCore := pos PosNat.one

def posPart : ZCore → Nat
  | zero  => 0
  | pos n => n.toNat
  | neg _ => 0

def negPart : ZCore → Nat
  | zero  => 0
  | pos _ => 0
  | neg n => n.toNat

private theorem nat_add_eq_zero_left {a b : Nat} (h : a + b = 0) : a = 0 := by
  cases a with
  | zero => rfl
  | succ a' =>
    rw [Nat.succ_add] at h
    exact Nat.noConfusion h

private theorem nat_shuffle_L (p b c d e : Nat) :
    (p + ((b + c) + d)) + e = (p + (e + d)) + (b + c) := by
  calc (p + ((b + c) + d)) + e
      = p + (((b + c) + d) + e) := Nat.add_assoc p ((b + c) + d) e
    _ = p + ((b + c) + (d + e)) := by rw [Nat.add_assoc (b + c) d e]
    _ = p + ((b + c) + (e + d)) := by rw [Nat.add_comm d e]
    _ = p + ((e + d) + (b + c)) := by rw [Nat.add_comm (b + c) (e + d)]
    _ = (p + (e + d)) + (b + c) := (Nat.add_assoc p (e + d) (b + c)).symm

private theorem nat_shuffle_L2 (n pxy pz b : Nat) :
    (n + (pxy + pz)) + b = n + ((pxy + b) + pz) := by
  calc (n + (pxy + pz)) + b
      = n + ((pxy + pz) + b) := Nat.add_assoc n (pxy + pz) b
    _ = n + (pxy + (pz + b)) := by rw [Nat.add_assoc pxy pz b]
    _ = n + (pxy + (b + pz)) := by rw [Nat.add_comm pz b]
    _ = n + ((pxy + b) + pz) := by rw [← Nat.add_assoc pxy b pz]

private theorem nat_shuffle_L3 (n e a pz : Nat) :
    n + ((e + a) + pz) = (n + (a + pz)) + e := by
  calc n + ((e + a) + pz)
      = n + ((a + e) + pz) := by rw [Nat.add_comm e a]
    _ = n + (a + (e + pz)) := by rw [Nat.add_assoc a e pz]
    _ = n + (a + (pz + e)) := by rw [Nat.add_comm e pz]
    _ = n + ((a + pz) + e) := by rw [← Nat.add_assoc a pz e]
    _ = (n + (a + pz)) + e := (Nat.add_assoc n (a + pz) e).symm

private theorem nat_shuffle_R (p a b c e : Nat) :
    (p + ((a + b) + c)) + e = (p + (a + e)) + (b + c) := by
  calc (p + ((a + b) + c)) + e
      = (p + (a + (b + c))) + e := by rw [Nat.add_assoc a b c]
    _ = p + ((a + (b + c)) + e) := Nat.add_assoc p (a + (b + c)) e
    _ = p + (a + ((b + c) + e)) := by rw [Nat.add_assoc a (b + c) e]
    _ = p + (a + (e + (b + c))) := by rw [Nat.add_comm (b + c) e]
    _ = p + ((a + e) + (b + c)) := by rw [← Nat.add_assoc a e (b + c)]
    _ = (p + (a + e)) + (b + c) := (Nat.add_assoc p (a + e) (b + c)).symm

private theorem nat_shuffle_R2 (n a e bc : Nat) :
    n + (a + (e + bc)) = (n + (a + bc)) + e := by
  calc n + (a + (e + bc))
      = n + (a + (bc + e)) := by rw [Nat.add_comm e bc]
    _ = n + ((a + bc) + e) := by rw [← Nat.add_assoc a bc e]
    _ = (n + (a + bc)) + e := (Nat.add_assoc n (a + bc) e).symm

theorem eq_of_balance (x y : ZCore)
    (h : x.posPart + y.negPart = y.posPart + x.negPart) : x = y := by
  cases x with
  | zero =>
    cases y with
    | zero => rfl
    | pos n =>
      change 0 + 0 = n.toNat + 0 at h
      rw [Nat.add_zero] at h
      exact False.elim (PosNat.toNat_ne_zero n h.symm)
    | neg n =>
      change 0 + n.toNat = 0 + 0 at h
      rw [Nat.zero_add] at h
      exact False.elim (PosNat.toNat_ne_zero n h)
  | pos a =>
    cases y with
    | zero =>
      change a.toNat + 0 = 0 + 0 at h
      rw [Nat.add_zero] at h
      exact False.elim (PosNat.toNat_ne_zero a h)
    | pos b =>
      change a.toNat + 0 = b.toNat + 0 at h
      rw [Nat.add_zero, Nat.add_zero] at h
      exact congrArg pos (PosNat.toNat_injective a b h)
    | neg b =>
      change a.toNat + b.toNat = 0 + 0 at h
      exact False.elim (PosNat.toNat_ne_zero a (nat_add_eq_zero_left h))
  | neg a =>
    cases y with
    | zero =>
      change 0 + 0 = 0 + a.toNat at h
      rw [Nat.zero_add, Nat.zero_add] at h
      exact False.elim (PosNat.toNat_ne_zero a h.symm)
    | pos b =>
      change 0 + 0 = b.toNat + a.toNat at h
      exact False.elim (PosNat.toNat_ne_zero b (nat_add_eq_zero_left h.symm))
    | neg b =>
      change 0 + b.toNat = 0 + a.toNat at h
      rw [Nat.zero_add, Nat.zero_add] at h
      exact congrArg neg (PosNat.toNat_injective a b h.symm)

theorem eq_of_common_balance (u v : ZCore) (A B : Nat)
    (hu : u.posPart + B = u.negPart + A)
    (hv : v.posPart + B = v.negPart + A) : u = v := by
  apply eq_of_balance
  have hbal : (u.posPart + v.negPart) + (A + B) = (v.posPart + u.negPart) + (A + B) := by
    calc (u.posPart + v.negPart) + (A + B)
        = (u.posPart + v.negPart) + (B + A) := by rw [Nat.add_comm A B]
      _ = u.posPart + (v.negPart + (B + A)) := Nat.add_assoc _ _ _
      _ = u.posPart + ((v.negPart + B) + A) := by rw [← Nat.add_assoc v.negPart B A]
      _ = u.posPart + ((B + v.negPart) + A) := by rw [Nat.add_comm v.negPart B]
      _ = u.posPart + (B + (v.negPart + A)) := by rw [Nat.add_assoc B v.negPart A]
      _ = (u.posPart + B) + (v.negPart + A) := (Nat.add_assoc _ _ _).symm
      _ = (u.negPart + A) + (v.posPart + B) := by rw [hu, ← hv]
      _ = (v.posPart + B) + (u.negPart + A) := Nat.add_comm _ _
      _ = v.posPart + (B + (u.negPart + A)) := Nat.add_assoc _ _ _
      _ = v.posPart + ((B + u.negPart) + A) := by rw [← Nat.add_assoc B u.negPart A]
      _ = v.posPart + ((u.negPart + B) + A) := by rw [Nat.add_comm B u.negPart]
      _ = v.posPart + (u.negPart + (B + A)) := by rw [Nat.add_assoc u.negPart B A]
      _ = (v.posPart + u.negPart) + (B + A) := (Nat.add_assoc _ _ _).symm
      _ = (v.posPart + u.negPart) + (A + B) := by rw [Nat.add_comm B A]
  exact nat_add_right_cancel hbal

def ofDiff : Nat → Nat → ZCore
  | 0,     0     => zero
  | m + 1, 0     => pos (PosNat.ofSucc m)
  | 0,     n + 1 => neg (PosNat.ofSucc n)
  | m + 1, n + 1 => ofDiff m n

theorem ofDiff_balance : ∀ m n : Nat, (ofDiff m n).posPart + n = (ofDiff m n).negPart + m
  | 0,     0     => rfl
  | m + 1, 0     => by
      change (PosNat.ofSucc m).toNat + 0 = 0 + (m + 1)
      rw [PosNat.toNat_ofSucc, Nat.add_zero, Nat.zero_add]
  | 0,     n + 1 => by
      change 0 + (n + 1) = (PosNat.ofSucc n).toNat + 0
      rw [PosNat.toNat_ofSucc, Nat.add_zero, Nat.zero_add]
  | m + 1, n + 1 => congrArg Nat.succ (ofDiff_balance m n)

def zAdd (x y : ZCore) : ZCore :=
  ofDiff (x.posPart + y.posPart) (x.negPart + y.negPart)

def zNeg : ZCore → ZCore
  | zero  => zero
  | pos n => neg n
  | neg n => pos n

def zMul : ZCore → ZCore → ZCore
  | zero,  _     => zero
  | _,     zero  => zero
  | pos a, pos b => pos (PosNat.posMul a b)
  | pos a, neg b => neg (PosNat.posMul a b)
  | neg a, pos b => neg (PosNat.posMul a b)
  | neg a, neg b => pos (PosNat.posMul a b)

theorem zAdd_balance (x y : ZCore) :
    (zAdd x y).posPart + (x.negPart + y.negPart) =
    (zAdd x y).negPart + (x.posPart + y.posPart) :=
  ofDiff_balance _ _

theorem zAdd_comm (x y : ZCore) : zAdd x y = zAdd y x := by
  unfold zAdd
  rw [Nat.add_comm x.posPart y.posPart, Nat.add_comm x.negPart y.negPart]

theorem zAdd_zero (x : ZCore) : zAdd x zero = x := by
  apply eq_of_common_balance _ _ x.posPart x.negPart
  · have h := zAdd_balance x zero
    change (zAdd x zero).posPart + (x.negPart + 0) = (zAdd x zero).negPart + (x.posPart + 0) at h
    rw [Nat.add_zero, Nat.add_zero] at h
    exact h
  · exact Nat.add_comm x.posPart x.negPart

theorem zAdd_neg (x : ZCore) : zAdd x (zNeg x) = zero := by
  have hp : (zNeg x).posPart = x.negPart := by cases x <;> rfl
  have hn : (zNeg x).negPart = x.posPart := by cases x <;> rfl
  apply eq_of_common_balance _ _ (x.posPart + x.negPart) (x.negPart + x.posPart)
  · have h := zAdd_balance x (zNeg x)
    rw [hp, hn] at h
    exact h
  · change 0 + (x.negPart + x.posPart) = 0 + (x.posPart + x.negPart)
    rw [Nat.add_comm x.negPart x.posPart]

theorem zAdd_assoc (x y z : ZCore) : zAdd (zAdd x y) z = zAdd x (zAdd y z) := by
  have hL : (zAdd (zAdd x y) z).posPart + ((x.negPart + y.negPart) + z.negPart) =
            (zAdd (zAdd x y) z).negPart + ((x.posPart + y.posPart) + z.posPart) := by
    have h1 := zAdd_balance (zAdd x y) z
    have h2 := zAdd_balance x y
    have hbal :
        ((zAdd (zAdd x y) z).posPart + ((x.negPart + y.negPart) + z.negPart)) + (zAdd x y).negPart =
        ((zAdd (zAdd x y) z).negPart + ((x.posPart + y.posPart) + z.posPart)) + (zAdd x y).negPart := by
      calc ((zAdd (zAdd x y) z).posPart + ((x.negPart + y.negPart) + z.negPart)) + (zAdd x y).negPart
          = ((zAdd (zAdd x y) z).posPart + ((zAdd x y).negPart + z.negPart)) + (x.negPart + y.negPart) :=
              nat_shuffle_L _ x.negPart y.negPart z.negPart (zAdd x y).negPart
        _ = ((zAdd (zAdd x y) z).negPart + ((zAdd x y).posPart + z.posPart)) + (x.negPart + y.negPart) := by
              rw [h1]
        _ = (zAdd (zAdd x y) z).negPart + (((zAdd x y).posPart + (x.negPart + y.negPart)) + z.posPart) :=
              nat_shuffle_L2 _ (zAdd x y).posPart z.posPart (x.negPart + y.negPart)
        _ = (zAdd (zAdd x y) z).negPart + (((zAdd x y).negPart + (x.posPart + y.posPart)) + z.posPart) := by
              rw [h2]
        _ = ((zAdd (zAdd x y) z).negPart + ((x.posPart + y.posPart) + z.posPart)) + (zAdd x y).negPart :=
              nat_shuffle_L3 _ (zAdd x y).negPart (x.posPart + y.posPart) z.posPart
    exact nat_add_right_cancel hbal
  have hR : (zAdd x (zAdd y z)).posPart + ((x.negPart + y.negPart) + z.negPart) =
            (zAdd x (zAdd y z)).negPart + ((x.posPart + y.posPart) + z.posPart) := by
    have h1 := zAdd_balance x (zAdd y z)
    have h2 := zAdd_balance y z
    have hbal :
        ((zAdd x (zAdd y z)).posPart + ((x.negPart + y.negPart) + z.negPart)) + (zAdd y z).negPart =
        ((zAdd x (zAdd y z)).negPart + ((x.posPart + y.posPart) + z.posPart)) + (zAdd y z).negPart := by
      calc ((zAdd x (zAdd y z)).posPart + ((x.negPart + y.negPart) + z.negPart)) + (zAdd y z).negPart
          = ((zAdd x (zAdd y z)).posPart + (x.negPart + (zAdd y z).negPart)) + (y.negPart + z.negPart) :=
              nat_shuffle_R _ x.negPart y.negPart z.negPart (zAdd y z).negPart
        _ = ((zAdd x (zAdd y z)).negPart + (x.posPart + (zAdd y z).posPart)) + (y.negPart + z.negPart) := by
              rw [h1]
        _ = (zAdd x (zAdd y z)).negPart + (x.posPart + ((zAdd y z).posPart + (y.negPart + z.negPart))) := by
              rw [Nat.add_assoc, Nat.add_assoc]
        _ = (zAdd x (zAdd y z)).negPart + (x.posPart + ((zAdd y z).negPart + (y.posPart + z.posPart))) := by
              rw [h2]
        _ = ((zAdd x (zAdd y z)).negPart + (x.posPart + (y.posPart + z.posPart))) + (zAdd y z).negPart :=
              nat_shuffle_R2 _ x.posPart (zAdd y z).negPart (y.posPart + z.posPart)
        _ = ((zAdd x (zAdd y z)).negPart + ((x.posPart + y.posPart) + z.posPart)) + (zAdd y z).negPart := by
              rw [← Nat.add_assoc x.posPart y.posPart z.posPart]
    exact nat_add_right_cancel hbal
  exact eq_of_common_balance _ _ ((x.posPart + y.posPart) + z.posPart)
    ((x.negPart + y.negPart) + z.negPart) hL hR

theorem zMul_comm (x y : ZCore) : zMul x y = zMul y x := by
  cases x <;> cases y <;>
    first | rfl | exact congrArg pos (PosNat.posMul_comm _ _) | exact congrArg neg (PosNat.posMul_comm _ _)

theorem zMul_assoc (x y z : ZCore) : zMul (zMul x y) z = zMul x (zMul y z) := by
  cases x <;> cases y <;> cases z <;>
    first | rfl | exact congrArg pos (PosNat.posMul_assoc _ _ _) | exact congrArg neg (PosNat.posMul_assoc _ _ _)

theorem zOne_mul (x : ZCore) : zMul one x = x := by
  cases x with
  | zero => rfl
  | pos a => exact congrArg pos (PosNat.posMul_one_left a)
  | neg a => exact congrArg neg (PosNat.posMul_one_left a)

theorem zMul_one (x : ZCore) : zMul x one = x := by
  cases x <;> rfl

theorem zMul_pos_posPart (a : PosNat) (w : ZCore) :
    (zMul (pos a) w).posPart = a.toNat * w.posPart := by
  cases w with
  | zero  => exact (Nat.mul_zero a.toNat).symm
  | pos b => exact PosNat.toNat_mul a b
  | neg _ => exact (Nat.mul_zero a.toNat).symm

theorem zMul_pos_negPart (a : PosNat) (w : ZCore) :
    (zMul (pos a) w).negPart = a.toNat * w.negPart := by
  cases w with
  | zero  => exact (Nat.mul_zero a.toNat).symm
  | pos _ => exact (Nat.mul_zero a.toNat).symm
  | neg b => exact PosNat.toNat_mul a b

theorem zMul_neg_posPart (a : PosNat) (w : ZCore) :
    (zMul (neg a) w).posPart = a.toNat * w.negPart := by
  cases w with
  | zero  => exact (Nat.mul_zero a.toNat).symm
  | pos _ => exact (Nat.mul_zero a.toNat).symm
  | neg b => exact PosNat.toNat_mul a b

theorem zMul_neg_negPart (a : PosNat) (w : ZCore) :
    (zMul (neg a) w).negPart = a.toNat * w.posPart := by
  cases w with
  | zero  => exact (Nat.mul_zero a.toNat).symm
  | pos b => exact PosNat.toNat_mul a b
  | neg _ => exact (Nat.mul_zero a.toNat).symm

theorem zMul_left_distrib (x y z : ZCore) : zMul x (zAdd y z) = zAdd (zMul x y) (zMul x z) := by
  cases x with
  | zero => rfl
  | pos a =>
    apply eq_of_common_balance _ _ (a.toNat * (y.posPart + z.posPart)) (a.toNat * (y.negPart + z.negPart))
    · rw [zMul_pos_posPart, zMul_pos_negPart, ← Nat.mul_add, ← Nat.mul_add]
      exact congrArg (Nat.mul a.toNat) (zAdd_balance y z)
    · have h := zAdd_balance (zMul (pos a) y) (zMul (pos a) z)
      rw [zMul_pos_posPart, zMul_pos_posPart, zMul_pos_negPart, zMul_pos_negPart,
          ← Nat.mul_add, ← Nat.mul_add] at h
      exact h
  | neg a =>
    apply eq_of_common_balance _ _ (a.toNat * (y.negPart + z.negPart)) (a.toNat * (y.posPart + z.posPart))
    · rw [zMul_neg_posPart, zMul_neg_negPart, ← Nat.mul_add, ← Nat.mul_add]
      exact congrArg (Nat.mul a.toNat) (zAdd_balance y z).symm
    · have h := zAdd_balance (zMul (neg a) y) (zMul (neg a) z)
      rw [zMul_neg_posPart, zMul_neg_posPart, zMul_neg_negPart, zMul_neg_negPart,
          ← Nat.mul_add, ← Nat.mul_add] at h
      exact h

theorem zMul_right_distrib (x y z : ZCore) : zMul (zAdd x y) z = zAdd (zMul x z) (zMul y z) := by
  rw [zMul_comm (zAdd x y) z, zMul_left_distrib, zMul_comm z x, zMul_comm z y]

theorem zMul_no_zero_divisors (x y : ZCore) (h : zMul x y = zero) : x = zero ∨ y = zero := by
  cases x with
  | zero => exact Or.inl rfl
  | pos _ =>
    cases y with
    | zero => exact Or.inr rfl
    | pos _ => exact nomatch h
    | neg _ => exact nomatch h
  | neg _ =>
    cases y with
    | zero => exact Or.inr rfl
    | pos _ => exact nomatch h
    | neg _ => exact nomatch h

/-- Concrete infinite characteristic-zero `SignedDomain` witness (`ℤ` built purely from `PosNat`). -/
def signedDomain : SignedDomain ZCore where
  zero := zero
  one := one
  add := zAdd
  neg := zNeg
  mul := zMul
  add_assoc := zAdd_assoc
  add_comm := zAdd_comm
  add_zero := zAdd_zero
  add_neg := zAdd_neg
  mul_assoc := zMul_assoc
  one_mul := zOne_mul
  mul_one := zMul_one
  left_distrib := zMul_left_distrib
  right_distrib := zMul_right_distrib
  mul_comm := zMul_comm
  no_zero_divisors := zMul_no_zero_divisors

theorem one_ne_zero : signedDomain.one ≠ signedDomain.zero := fun h => nomatch h

theorem one_add_one_ne_zero : signedDomain.add signedDomain.one signedDomain.one ≠ signedDomain.zero :=
  fun h => nomatch h

/-- Extent-branch measurement function (`V₀(0) = 0`, `V₀(b) = 1` for `b ≠ 0`, `V_{d+1}(b) = b^(d+1)`). -/
def extentMeasFn : Nat → ZCore → ZCore
  | 0,     zero  => zero
  | 0,     pos _ => one
  | 0,     neg _ => one
  | d + 1, b     => AssocSemiring.powR signedDomain.toAssocSemiring b (d + 1)

private theorem extentMeasFn_pos (a : PosNat) :
    ∀ d : Nat, extentMeasFn d (pos a) = AssocSemiring.powR signedDomain.toAssocSemiring (pos a) d
  | 0     => rfl
  | _ + 1 => rfl

private theorem extentMeasFn_neg (a : PosNat) :
    ∀ d : Nat, extentMeasFn d (neg a) = AssocSemiring.powR signedDomain.toAssocSemiring (neg a) d
  | 0     => rfl
  | _ + 1 => rfl

private theorem extentMeasFn_zero_succ (k : Nat) : extentMeasFn (k + 1) zero = zero :=
  AssocSemiring.powR_zero_pos signedDomain.toAssocSemiring k

/-- Extent branch (`0^0 = 0`) realizing `DimMeasure` on `ZCore`. -/
def extentMeasure : DimMeasure signedDomain where
  meas := extentMeasFn
  meas_one b := zOne_mul b
  meas_add_dim d₁ d₂ b := by
    cases b with
    | zero =>
      cases d₁ with
      | zero =>
        cases d₂ with
        | zero => rfl
        | succ k =>
          change extentMeasFn (0 + (k + 1)) zero = zMul zero (extentMeasFn (k + 1) zero)
          rw [Nat.zero_add, extentMeasFn_zero_succ k]
          rfl
      | succ k₁ =>
        cases d₂ with
        | zero =>
          change extentMeasFn ((k₁ + 1) + 0) zero = zMul (extentMeasFn (k₁ + 1) zero) zero
          rw [Nat.add_zero, extentMeasFn_zero_succ k₁]
          rfl
        | succ k₂ =>
          change extentMeasFn (((k₁ + 1) + k₂) + 1) zero =
                 zMul (extentMeasFn (k₁ + 1) zero) (extentMeasFn (k₂ + 1) zero)
          rw [extentMeasFn_zero_succ, extentMeasFn_zero_succ, extentMeasFn_zero_succ]
          rfl
    | pos a =>
      rw [extentMeasFn_pos a (d₁ + d₂), extentMeasFn_pos a d₁, extentMeasFn_pos a d₂]
      exact AssocSemiring.powR_add signedDomain.toAssocSemiring (pos a) d₁ d₂
    | neg a =>
      rw [extentMeasFn_neg a (d₁ + d₂), extentMeasFn_neg a d₁, extentMeasFn_neg a d₂]
      exact AssocSemiring.powR_add signedDomain.toAssocSemiring (neg a) d₁ d₂

/-- Sharpness of the `0^0` seam: both `V₀(0) = 0` and `V₀(0) = 1` are realized by genuine
    dimensional measures on `ZCore`, and they differ (`0 ≠ 1`). -/
theorem zero_pow_zero_seam_sharp :
    extentMeasure.meas 0 signedDomain.zero = signedDomain.zero ∧
    (DimMeasure.pointCountMeasure signedDomain).meas 0 signedDomain.zero = signedDomain.one ∧
    extentMeasure.meas 0 signedDomain.zero ≠
      (DimMeasure.pointCountMeasure signedDomain).meas 0 signedDomain.zero :=
  ⟨rfl, rfl, fun h => nomatch h⟩

end ZCore

/-! ### 4.3 Model 3: Finite Field `F3` (`SignedDomain` with `1 ≠ 0` and `1 + 1 ≠ 0`) -/

inductive F3 : Type where
  | z0 | z1 | z2

namespace F3

def add : F3 → F3 → F3
  | z0, y  => y
  | z1, z0 => z1 | z1, z1 => z2 | z1, z2 => z0
  | z2, z0 => z2 | z2, z1 => z0 | z2, z2 => z1

def neg : F3 → F3
  | z0 => z0 | z1 => z2 | z2 => z1

def mul : F3 → F3 → F3
  | z0, _  => z0
  | z1, y  => y
  | z2, z0 => z0 | z2, z1 => z2 | z2, z2 => z1

def signedDomain : SignedDomain F3 where
  zero := z0
  one := z1
  add := add
  neg := neg
  mul := mul
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_neg := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  no_zero_divisors := fun a b h => by
    cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | exact nomatch h

theorem f3_both_locks_hold :
    signedDomain.one ≠ signedDomain.zero ∧
    signedDomain.add signedDomain.one signedDomain.one ≠ signedDomain.zero :=
  ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

end F3

/-! ### 4.4 Sharpness Witness A: `ZeroRing` (`1 = 0` Collapses All 7 Nonnegative Locks) -/

namespace ZeroRing

def signedDomain : SignedDomain Unit where
  zero := ()
  one := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  mul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  add_zero := fun _ => rfl
  add_neg := fun _ => rfl
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  left_distrib := fun _ _ _ => rfl
  right_distrib := fun _ _ _ => rfl
  mul_comm := fun _ _ => rfl
  no_zero_divisors := fun _ _ _ => Or.inl rfl

theorem sharpness_zero_ring :
    signedDomain.one = signedDomain.zero ∧
    signedDomain.add signedDomain.one signedDomain.one = signedDomain.one ∧
    (∃ ω, signedDomain.add ω signedDomain.one = ω) ∧
    (∃ ω, signedDomain.mul signedDomain.zero ω = signedDomain.one) :=
  ⟨rfl, rfl, ⟨(), rfl⟩, ⟨(), rfl⟩⟩

end ZeroRing

/-! ### 4.5 Sharpness Witness B: `F2` (`1 ≠ 0` Holds, `1 + 1 = 0` Breaks Signed Lock) -/

namespace F2

def add : Bool → Bool → Bool
  | false, y     => y
  | true,  false => true
  | true,  true  => false

def mul : Bool → Bool → Bool
  | false, _     => false
  | true,  false => false
  | true,  true  => true

def signedDomain : SignedDomain Bool where
  zero := false
  one := true
  add := add
  neg := fun x => x
  mul := mul
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_neg := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  no_zero_divisors := fun a b h => by
    cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | exact nomatch h

/-- `F2` satisfies `1 ≠ 0` (all 7 nonnegative locks) while breaking `1 + 1 ≠ 0` and `+1 ≠ -1`. -/
theorem sharpness_f2 :
    signedDomain.one ≠ signedDomain.zero ∧
    signedDomain.add signedDomain.one signedDomain.one = signedDomain.zero ∧
    signedDomain.one = signedDomain.neg signedDomain.one :=
  ⟨fun h => Bool.noConfusion h, rfl, rfl⟩

end F2

/-! ### 4.6 Sharpness Witness C: `BoolMax` (Dropping `add_left_cancel` Breaks `1 + 1 ≠ 1` Despite `1 ≠ 0`) -/

/-- Semiring laws WITHOUT `add_left_cancel`, used strictly to prove cancellation is sharp. -/
structure NonCancelSemiring (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

namespace BoolMax

def add : Bool → Bool → Bool
  | false, y => y
  | true,  _ => true

def mul : Bool → Bool → Bool
  | false, _     => false
  | true,  false => false
  | true,  true  => true

def model : NonCancelSemiring Bool where
  zero := false
  one := true
  add := add
  mul := mul
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  add_zero := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

/-- Without `add_left_cancel`, `1 ≠ 0` can coexist with `1 + 1 = 1` and `ω + 1 = ω`. -/
theorem sharpness_cancellation_needed :
    model.one ≠ model.zero ∧
    model.add model.one model.one = model.one ∧
    (∃ ω, model.add ω model.one = ω) ∧
    ¬ (∀ a b c, model.add a b = model.add a c → b = c) := by
  refine ⟨fun h => Bool.noConfusion h, rfl, ⟨true, rfl⟩, ?_⟩
  intro hcan
  exact Bool.noConfusion (hcan true false true rfl)

end BoolMax

/-! ## Section 5: Exhaustive Axiom Audit (Expected: Zero Axioms on Every Public Theorem) -/

-- Section 0: Pure-Logic Floor
#print axioms exists_refutes_void
#print axioms negation_forbids_all_true_and_all_false
#print axioms no_max_under_strict_advance
#print axioms order_separates_extremes
#print axioms subsingleton_contrast_collapse
#print axioms zeroD_single_slot_collapse

-- Section 1: Zero-Free Arithmetic (`PosNat`, `PosRat`, `Bij9`)
#print axioms PosNat.no_zero_and_no_add_infinity
#print axioms PosNat.no_zero_and_no_mul_infinity
#print axioms PosNat.no_max_posNat
#print axioms PosNat.posMul_left_cancel
#print axioms PosRat.prEq_refl
#print axioms PosRat.prEq_symm
#print axioms PosRat.prEq_trans
#print axioms PosRat.prAdd_congr
#print axioms PosRat.prMul_congr
#print axioms PosRat.prDiv_congr
#print axioms PosRat.prDiv_self_eq_one
#print axioms PosRat.prDiv_mul_cancel
#print axioms PosRat.prDiv_eq_one_iff_eq
#print axioms Bij9.every_posNat_written_without_zero
#print axioms Bij9.valBij9_injective
#print axioms Bij9.fromPosNat_valBij9

-- Section 2: Minimal Decoupled Algebraic Hierarchy
#print axioms AddCancelSemiring.zero_erasable_correspondence
#print axioms AddCancelSemiring.promotion_of_invariance
#print axioms AddCancelSemiring.no_change_iff_zero
#print axioms AddCancelSemiring.mul_zero_forced
#print axioms AddCancelSemiring.zero_mul_forced
#print axioms AddCancelSemiring.unique_mul_invariant
#print axioms AddCancelSemiring.self_add_collapse
#print axioms AddCancelSemiring.double_collapse
#print axioms AddCancelSemiring.add_one_collapse
#print axioms AddCancelSemiring.zero_inv_collapse
#print axioms AddCancelSemiring.div_by_zero_split
#print axioms AddCancelSemiring.one_add_one_ne_one_iff_one_ne_zero
#print axioms AddCancelSemiring.has_mul_singularity_iff_one_ne_zero
#print axioms AddCancelSemiring.zero_is_singularity_iff_one_ne_zero
#print axioms AddCancelSemiring.no_add_one_absorb_iff_one_ne_zero
#print axioms AddCancelSemiring.no_zero_inv_iff_one_ne_zero
#print axioms AddCancelSemiring.time_persists_inside_zero
#print axioms AssocSemiring.recip_conservation
#print axioms AssocSemiring.powR_recip_conservation
#print axioms AssocSemiring.recip_subdiv_nonzero_iff_one_ne_zero
#print axioms AssocSemiring.nonnegative_seven_way_lock
#print axioms SignedRing.add_left_cancel
#print axioms SignedRing.one_add_one_ne_zero_implies_one_ne_zero
#print axioms SignedRing.one_add_one_ne_zero_iff_one_ne_neg_one
#print axioms SignedDomain.one_add_one_ne_zero_iff_unique_signless_zero
#print axioms SignedDomain.order_gap
#print axioms SignedDomain.order_gap_zero_iff

-- Section 3: Independent Dimensional-Measure Correspondence & `0^0` Dichotomy
#print axioms DimMeasure.meas_eq_pow_pos
#print axioms DimMeasure.meas_zero_extent
#print axioms DimMeasure.meas_unit_extent
#print axioms DimMeasure.meas_zero_dim_dichotomy
#print axioms DimMeasure.meas_zero_dim_nonzero
#print axioms DimMeasure.meas_zero_dim_zero_dichotomy
#print axioms DimMeasure.meas_recip_conservation
#print axioms DimMeasure.pointCountMeasure_zero_zero

-- Section 4: Concrete Models & Sharpness Witnesses
#print axioms Nat0.one_ne_zero
#print axioms ZCore.one_ne_zero
#print axioms ZCore.one_add_one_ne_zero
#print axioms ZCore.zero_pow_zero_seam_sharp
#print axioms F3.f3_both_locks_hold
#print axioms ZeroRing.sharpness_zero_ring
#print axioms F2.sharpness_f2
#print axioms BoolMax.sharpness_cancellation_needed

end InvariantMechanics
