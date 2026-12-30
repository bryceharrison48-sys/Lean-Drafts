/-!
# The Principle of Singular Distinction (Distinction-Conversion)

Foundational zero-dependency formalization establishing that complete absence of
distinction across one respect necessarily establishes an absolute distinction
across a dual respect:
- `absence_establishes_separation` & `general_riddle_unique_identification`:
  complete probe-invariance separates an element from every varying candidate
  and uniquely identifies it whenever an identity probe and equalizing probe exist;
- `indivisible_unity_constitutes_distinction`: zero internal distinction coupled
  with two-sided bounded contrast uniquely characterizes a single indivisible unit
  (separating Unity from both Nothing and Unrestricted Totality);
- `single_occurrence_unity_distinction_and_order`: a single occurrence on a
  carrier with zero internal plurality (`∀ x y, x = y`) separates Absence from
  Presence and distinguishes execution order (`eraseSel ∘ fillSel ≠ fillSel ∘ eraseSel`);
- `unital_eraser_self_absorbing_and_unique`: in any binary operation with a
  two-sided Unity `1` (no ring or distributivity axioms), any input-blind element
  outputs itself and is unique—excluding any second absorbing `∞`;
- `multiplier_riddle_and_unity_duality`, `zero_times_one_asymmetric_roles`,
  `six_simultaneous_consequences_of_zero_mul`, and `all_or_nothing_cliffs_in_domain`:
  complete arithmetic realization of the `0` riddle, Unity `1`, order-commutator
  dual identification, `0 × 1 = 0` role asymmetry, all six simultaneous answers
  of `0 * x = 0`, and the two All-or-Nothing cliffs in integral domains;
- `invariant_identity_isolates_occurrence_distinction` &
  `origin_absence_establishes_unbounded_time_distinction`: complete invariance of
  abstract identity isolates occurrence distinction, and complete absence of
  predecessors at an origin establishes unbounded distinct progression stages.

## Implementation Notes

Written strictly in Lean 4 Core (`Init` prelude only) with zero imports, zero
tactics, zero `sorry`, zero `Nat.` library lemmas, and zero reliance on
`Classical.choice`, `propext`, or `Quot.sound`.
-/

universe u v w

namespace InvariantMechanics.SingularDistinction

/-! ## 1. The General Pre-Numerical Law of Singular Distinction -/

/-- Complete absence of output distinction across all probes `x₁, x₂ : X`. -/
def ProbeInvariant {A : Type u} {X : Type v} {Y : Type w}
    (E : A → X → Y) (a : A) : Prop :=
  ∀ x₁ x₂ : X, E a x₁ = E a x₂

/-- Presence of at least one output distinction across probes in `X`. -/
def DistinguishesProbes {A : Type u} {X : Type v} {Y : Type w}
    (E : A → X → Y) (b : A) : Prop :=
  ∃ x₁ x₂ : X, E b x₁ ≠ E b x₂

/-- Complete absence of probe-distinction in `a` unconditionally distinguishes
    `a` from every candidate `b` that varies on even one pair of probes. -/
theorem absence_establishes_separation {A : Type u} {X : Type v} {Y : Type w}
    (E : A → X → Y) (a b : A)
    (ha : ProbeInvariant E a) (hb : DistinguishesProbes E b) : a ≠ b :=
  fun h_eq =>
    match hb with
    | ⟨x₁, x₂, hne⟩ =>
        hne (Eq.trans
          (congrArg (fun c => E c x₁) (Eq.symm h_eq))
          (Eq.trans (ha x₁ x₂) (congrArg (fun c => E c x₂) h_eq)))

/-- General Pre-Arithmetic Riddle Theorem: in any system with an identity-revealing
    probe `u` (`E a u = a`) and an equalizing probe `z` (`E a z = a₀`) for a
    probe-invariant `a₀`, complete absence of probe-distinction uniquely identifies
    `m = a₀`, and every `m ≠ a₀` is forced to distinguish `u` from `z`. -/
theorem general_riddle_unique_identification {A : Type u} {X : Type v}
    (E : A → X → A) (u z : X) (a₀ : A)
    (hu  : ∀ a : A, E a u = a)
    (hz  : ∀ a : A, E a z = a₀)
    (ha₀ : ProbeInvariant E a₀) :
    (∀ m : A, ProbeInvariant E m ↔ m = a₀) ∧
    (∀ m : A, m ≠ a₀ → DistinguishesProbes E m) :=
  ⟨fun m =>
     ⟨fun hm => Eq.trans (Eq.symm (hu m)) (Eq.trans (hm u z) (hz m)),
      fun hm x₁ x₂ =>
        Eq.trans (congrArg (fun c => E c x₁) hm)
          (Eq.trans (ha₀ x₁ x₂) (congrArg (fun c => E c x₂) (Eq.symm hm)))⟩,
   fun m hne =>
     ⟨u, z, fun heq => hne (Eq.trans (Eq.symm (hu m)) (Eq.trans heq (hz m)))⟩⟩

/-! ## 2. Indivisible Unity & Single Occurrence (Zero Internal Plurality) -/

/-- Complete absence of internal distinction within `D`. -/
def InternallyIndivisible {L : Type u} (D : L → Prop) : Prop :=
  ∀ x y : L, D x → D y → x = y

/-- Constituting a two-sided distinction (inhabited inside and inhabited outside). -/
def BoundedDistinction {L : Type u} (D : L → Prop) : Prop :=
  (∃ a : L, D a) ∧ (∃ b : L, ¬ D b)

/-- Nothing (`∀ x, ¬ D x`) and Unrestricted Totality (`∀ x, D x`) fail `BoundedDistinction`,
    whereas zero internal distinction coupled with `BoundedDistinction` uniquely
    characterizes a single indivisible Unity (`∀ x, D x ↔ x = u` with `u ≠ b`). -/
theorem indivisible_unity_constitutes_distinction {L : Type u} (D : L → Prop) :
    ((∀ x : L, ¬ D x) → ¬ BoundedDistinction D) ∧
    ((∀ x : L, D x) → ¬ BoundedDistinction D) ∧
    ((InternallyIndivisible D ∧ BoundedDistinction D) ↔
      ∃ u b : L, u ≠ b ∧ ¬ D b ∧ (∀ x : L, D x ↔ x = u)) :=
  ⟨fun hemp ⟨⟨a, ha⟩, _⟩ => hemp a ha,
   fun hall ⟨_, ⟨b, hnb⟩⟩ => hnb (hall b),
   ⟨fun ⟨hind, ⟨⟨u, hu⟩, ⟨b, hnb⟩⟩⟩ =>
      ⟨u, b,
       fun hub => hnb (Eq.mp (congrArg D hub) hu),
       hnb,
       fun x =>
         ⟨fun hx => hind x u hx hu,
          fun hxu => Eq.mp (congrArg D (Eq.symm hxu)) hu⟩⟩,
    fun ⟨u, b, _, hnb, hiff⟩ =>
      ⟨fun x y hx hy => Eq.trans ((hiff x).mp hx) (Eq.symm ((hiff y).mp hy)),
       ⟨⟨u, (hiff u).mpr rfl⟩, ⟨b, hnb⟩⟩⟩⟩⟩

def eraseSel {X : Type u} : (X → Prop) → (X → Prop) := fun _ _ => False
def fillSel  {X : Type u} : (X → Prop) → (X → Prop) := fun _ _ => True

/-- Even on a carrier `X` with zero internal plurality (`∀ x y, x = y` — no second
    occurrence in `X`), a single occurrence `u : X` separates Absence from Presence
    and distinguishes execution order (`eraseSel (fillSel S) ≠ fillSel (eraseSel S)`). -/
theorem single_occurrence_unity_distinction_and_order {X : Type u}
    (u : X) (h_indiv : ∀ x y : X, x = y) (S : X → Prop) :
    (∀ x y : X, x = y) ∧
    (∀ S₁ S₂ : X → Prop, eraseSel S₁ = eraseSel S₂) ∧
    (∀ S₁ S₂ : X → Prop, fillSel S₁ = fillSel S₂) ∧
    (eraseSel S ≠ fillSel S) ∧
    (eraseSel (fillSel S) ≠ fillSel (eraseSel S)) :=
  ⟨h_indiv,
   fun _ _ => rfl,
   fun _ _ => rfl,
   fun h_eq =>
     Eq.mp (Eq.symm (congrArg (fun f : X → Prop => f u) h_eq)) True.intro,
   fun h_ord =>
     Eq.mp (Eq.symm (congrArg (fun f : X → Prop => f u) h_ord)) True.intro⟩

/-! ## 3. Unital Binary Operations: Unique Identity & Unique Input-Eraser (No `∞` Absorber) -/

/-- In any binary operation `op` with a two-sided identity `one` (zero ring axioms):
    (1) any left- and right-identities coincide (`u₁ = u₂`),
    (2) any left-indiscriminate element outputs itself (`op zL x = zL`), and
    (3) any left- and right-indiscriminate elements coincide (`zL = zR`), ruling
        out any second absorbing element alongside `0`. -/
theorem unital_eraser_self_absorbing_and_unique {X : Type u}
    (op : X → X → X) (one : X)
    (hone_l : ∀ a : X, op one a = a)
    (hone_r : ∀ a : X, op a one = a) :
    (∀ u₁ u₂ : X, (∀ a, op u₁ a = a) → (∀ a, op a u₂ = a) → u₁ = u₂) ∧
    (∀ zL : X, (∀ x y : X, op zL x = op zL y) → ∀ x : X, op zL x = zL) ∧
    (∀ zL zR : X,
      (∀ x y : X, op zL x = op zL y) →
      (∀ x y : X, op x zR = op y zR) →
      zL = zR) :=
  ⟨fun u₁ u₂ hu₁ hu₂ => Eq.trans (Eq.symm (hu₂ u₁)) (hu₁ u₂),
   fun zL hzL x => Eq.trans (hzL x one) (hone_r zL),
   fun zL zR hzL hzR =>
     have hL : op zL zR = zL := Eq.trans (hzL zR one) (hone_r zL)
     have hR : op zL zR = zR := Eq.trans (hzR zL one) (hone_l zR)
     Eq.trans (Eq.symm hL) hR⟩

/-! ## 4. Arithmetic Realization: The `0` Riddle, Unity `1`, `0 × 1 = 0`, and the 6 Questions -/

/-- Minimal elementary semiring (does not assume `1 ≠ 0` upfront). -/
structure ElemSemiring (R : Type u) where
  zero            : R
  one             : R
  add             : R → R → R
  mul             : R → R → R
  add_zero        : ∀ a, add a zero = a
  zero_add        : ∀ a, add zero a = a
  add_left_cancel : ∀ a b c, add a b = add a c → b = c
  one_mul         : ∀ a, mul one a = a
  mul_one         : ∀ a, mul a one = a
  distrib_l       : ∀ x a b, mul x (add a b) = add (mul x a) (mul x b)
  distrib_r       : ∀ a b x, mul (add a b) x = add (mul a x) (mul b x)

namespace ElemSemiring

theorem no_change_iff_zero {R : Type u} (A : ElemSemiring R) (a z : R) :
    A.add a z = a ↔ z = A.zero :=
  ⟨fun h => A.add_left_cancel a z A.zero (Eq.trans h (Eq.symm (A.add_zero a))),
   fun hz => Eq.trans (congrArg (A.add a) hz) (A.add_zero a)⟩

theorem mul_zero {R : Type u} (A : ElemSemiring R) (a : R) : A.mul a A.zero = A.zero :=
  (no_change_iff_zero A (A.mul a A.zero) (A.mul a A.zero)).mp
    (Eq.trans (Eq.symm (A.distrib_l a A.zero A.zero))
      (congrArg (A.mul a) (A.add_zero A.zero)))

theorem zero_mul {R : Type u} (A : ElemSemiring R) (a : R) : A.mul A.zero a = A.zero :=
  (no_change_iff_zero A (A.mul A.zero a) (A.mul A.zero a)).mp
    (Eq.trans (Eq.symm (A.distrib_r A.zero A.zero a))
      (congrArg (fun z => A.mul z a) (A.add_zero A.zero)))

theorem all_zero_of_one_eq_zero {R : Type u} (A : ElemSemiring R)
    (h10 : A.one = A.zero) (x : R) : x = A.zero :=
  Eq.trans (Eq.symm (A.mul_one x)) (Eq.trans (congrArg (A.mul x) h10) (mul_zero A x))

/-- Complete dual identification of `0` and `1`:
    1. Multiplier riddle: `(∀ x y, m * x = m * y) ↔ m = 0`
    2. Input preservation: `(∀ x, u * x = x) ↔ u = 1`
    3. Order-blindness across all multipliers: `(∀ b x, b*(x + a) = b*x + a) ↔ a = 0`
    4. Order-blindness across all shifts: `(∀ a x, b*(x + a) = b*x + a) ↔ b = 1`
    5. Existence of any distinction in `R`: `(∃ x y : R, x ≠ y) ↔ 1 ≠ 0` -/
theorem multiplier_riddle_and_unity_duality {R : Type u} (A : ElemSemiring R) :
    (∀ m : R, (∀ x y : R, A.mul m x = A.mul m y) ↔ m = A.zero) ∧
    (∀ u : R, (∀ x : R, A.mul u x = x) ↔ u = A.one) ∧
    (∀ a : R, (∀ b x : R, A.mul b (A.add x a) = A.add (A.mul b x) a) ↔ a = A.zero) ∧
    (∀ b : R, (∀ a x : R, A.mul b (A.add x a) = A.add (A.mul b x) a) ↔ b = A.one) ∧
    ((∃ x y : R, x ≠ y) ↔ A.one ≠ A.zero) :=
  ⟨fun m =>
     ⟨fun hm => Eq.trans (Eq.symm (A.mul_one m)) (Eq.trans (hm A.one A.zero) (mul_zero A m)),
      fun hm0 x y =>
        Eq.trans (congrArg (fun z => A.mul z x) hm0)
          (Eq.trans (zero_mul A x)
            (Eq.symm (Eq.trans (congrArg (fun z => A.mul z y) hm0) (zero_mul A y))))⟩,
   fun u =>
     ⟨fun hu => Eq.trans (Eq.symm (A.mul_one u)) (hu A.one),
      fun hu1 x => Eq.trans (congrArg (fun z => A.mul z x) hu1) (A.one_mul x)⟩,
   fun a =>
     ⟨fun h =>
        have h1 := h A.zero A.zero
        have hL := zero_mul A (A.add A.zero a)
        have hR := Eq.trans (congrArg (fun z => A.add z a) (zero_mul A A.zero)) (A.zero_add a)
        Eq.trans (Eq.symm hR) (Eq.trans (Eq.symm h1) hL),
      fun ha0 b x =>
        Eq.trans (congrArg (fun z => A.mul b (A.add x z)) ha0)
          (Eq.trans (congrArg (A.mul b) (A.add_zero x))
            (Eq.symm (Eq.trans (congrArg (A.add (A.mul b x)) ha0) (A.add_zero (A.mul b x)))))⟩,
   fun b =>
     ⟨fun h =>
        have h1 := h A.one A.zero
        have hL := Eq.trans (congrArg (A.mul b) (A.zero_add A.one)) (A.mul_one b)
        have hR := Eq.trans (congrArg (fun z => A.add z A.one) (mul_zero A b)) (A.zero_add A.one)
        Eq.trans (Eq.symm hL) (Eq.trans h1 hR),
      fun hb1 a x =>
        Eq.trans (congrArg (fun z => A.mul z (A.add x a)) hb1)
          (Eq.trans (A.one_mul (A.add x a))
            (Eq.symm (congrArg (fun z => A.add z a)
              (Eq.trans (congrArg (fun z => A.mul z x) hb1) (A.one_mul x)))))⟩,
   ⟨fun ⟨x, y, hxy⟩ h10 =>
      hxy (Eq.trans (all_zero_of_one_eq_zero A h10 x)
            (Eq.symm (all_zero_of_one_eq_zero A h10 y))),
    fun h10 => ⟨A.one, A.zero, h10⟩⟩⟩

/-- The `0 × 1 = 0` Asymmetric Role Theorem:
    `1 * 0 = 0` and `0 * 1 = 0` produce the identical scalar outcome `0`, while
    `L₁ = (1 * ·)` preserves every input distinction and fixes `0`, whereas
    `L₀ = (0 * ·)` eliminates every input distinction and displaces `1 ↦ 0` (`L₀ ≠ L₁`). -/
theorem zero_times_one_asymmetric_roles {R : Type u} (A : ElemSemiring R)
    (h10 : A.one ≠ A.zero) :
    let actZero : R → R := A.mul A.zero
    let actOne  : R → R := A.mul A.one
    (actOne A.zero = A.zero ∧ actZero A.one = A.zero ∧ A.mul A.zero A.one = A.zero) ∧
    (∀ x y : R, x ≠ y → actOne x ≠ actOne y) ∧
    (∀ x y : R, actZero x = actZero y) ∧
    (actZero A.one ≠ A.one ∧ actZero ≠ actOne) :=
  ⟨⟨A.one_mul A.zero, zero_mul A A.one, A.mul_one A.zero⟩,
   fun x y hxy heq =>
     hxy (Eq.trans (Eq.symm (A.one_mul x)) (Eq.trans heq (A.one_mul y))),
   fun x y => Eq.trans (zero_mul A x) (Eq.symm (zero_mul A y)),
   ⟨fun h => h10 (Eq.symm (Eq.trans (Eq.symm (zero_mul A A.one)) h)),
    fun hfn =>
      h10 (Eq.symm (Eq.trans (Eq.symm (zero_mul A A.one))
        (Eq.trans (congrArg (fun f : R → R => f A.one) hfn) (A.one_mul A.one))))⟩⟩

/-- Sequential multiplication chain from an initial accumulator. -/
def chainMul {R : Type u} (A : ElemSemiring R) : R → List R → R
  | acc, []      => acc
  | acc, m :: ms => chainMul A (A.mul acc m) ms

/-- Elapsed step count of a multiplication chain. -/
def chainSteps {R : Type u} : List R → Nat
  | []      => 0
  | _ :: ms => chainSteps ms + 1

theorem chainMul_zero {R : Type u} (A : ElemSemiring R) :
    ∀ ms : List R, chainMul A A.zero ms = A.zero
  | []      => rfl
  | m :: ms =>
      Eq.trans (congrArg (fun z => chainMul A z ms) (zero_mul A m)) (chainMul_zero A ms)

private def predNat : Nat → Nat
  | 0     => 0
  | n + 1 => n

private theorem succ_ne_self : ∀ n : Nat, n + 1 ≠ n
  | 0,     h => nomatch h
  | n + 1, h => succ_ne_self n (congrArg predNat h)

/-- All Six Simultaneous Answers of Multiplication by Zero (`1 ≠ 0`):
    1. Result: always `0`.
    2. How many distinct results possible: exactly One (`0`).
    3. Which inputs permitted: All (`∀ x, 0 * x = 0`).
    4. Which inputs produce another result (`a ≠ 0`): None (inhabited by `a = 1`).
    5. How many multiplications can be performed: no prescribed last count
       (`chainSteps (m :: ms) ≠ chainSteps ms`, while value remains `0`).
    6. How many actually occurred: undetermined by the result (distinct step counts
       yield identical scalar `0`, blocking any recovery map `R → Nat`). -/
theorem six_simultaneous_consequences_of_zero_mul {R : Type u} (A : ElemSemiring R)
    (h10 : A.one ≠ A.zero) :
    (∀ x : R, A.mul A.zero x = A.zero) ∧
    ((∃ y : R, ∃ x : R, A.mul A.zero x = y) ∧
      ∀ y₁ y₂ : R,
        (∃ x₁ : R, A.mul A.zero x₁ = y₁) →
        (∃ x₂ : R, A.mul A.zero x₂ = y₂) → y₁ = y₂) ∧
    (∀ x : R, A.mul A.zero x = A.zero) ∧
    ((∀ a : R, a ≠ A.zero → ¬ ∃ x : R, A.mul A.zero x = a) ∧
      (∃ a : R, ¬ ∃ x : R, A.mul A.zero x = a)) ∧
    (∀ (m : R) (ms : List R),
      chainMul A A.zero (m :: ms) = A.zero ∧
      chainSteps (m :: ms) ≠ chainSteps ms) ∧
    (∀ ms₁ ms₂ : List R,
      chainSteps ms₁ ≠ chainSteps ms₂ →
      chainMul A A.zero ms₁ = chainMul A A.zero ms₂ ∧
      ¬ ∃ recover : R → Nat,
          recover (chainMul A A.zero ms₁) = chainSteps ms₁ ∧
          recover (chainMul A A.zero ms₂) = chainSteps ms₂) :=
  ⟨zero_mul A,
   ⟨⟨A.zero, A.zero, zero_mul A A.zero⟩,
    fun _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ =>
      Eq.trans (Eq.symm hx₁) (Eq.trans (zero_mul A x₁) (Eq.trans (Eq.symm (zero_mul A x₂)) hx₂))⟩,
   zero_mul A,
   ⟨fun _ ha ⟨x, hx⟩ => ha (Eq.trans (Eq.symm hx) (zero_mul A x)),
    ⟨A.one, fun ⟨x, hx⟩ => h10 (Eq.symm (Eq.trans (Eq.symm (zero_mul A x)) hx))⟩⟩,
   fun m ms => ⟨chainMul_zero A (m :: ms), succ_ne_self (chainSteps ms)⟩,
   fun ms₁ ms₂ h_steps =>
     have h_same : chainMul A A.zero ms₁ = chainMul A A.zero ms₂ :=
       Eq.trans (chainMul_zero A ms₁) (Eq.symm (chainMul_zero A ms₂))
     ⟨h_same,
      fun ⟨recover, hr₁, hr₂⟩ =>
        h_steps (Eq.trans (Eq.symm hr₁) (Eq.trans (congrArg recover h_same) hr₂))⟩⟩

end ElemSemiring

/-- Integral domain structure for the two All-or-Nothing Distinction/Displacement Cliffs. -/
structure ElemDomain (R : Type u) extends ElemSemiring R where
  neg         : R → R
  add_assoc   : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm    : ∀ a b, add a b = add b a
  add_neg     : ∀ a, add a (neg a) = zero
  no_zero_div : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  one_ne_zero : one ≠ zero

namespace ElemDomain

def sub {R : Type u} (D : ElemDomain R) (a b : R) : R :=
  D.add a (D.neg b)

theorem mul_neg {R : Type u} (D : ElemDomain R) (a b : R) :
    D.mul a (D.neg b) = D.neg (D.mul a b) :=
  D.add_left_cancel (D.mul a b) (D.mul a (D.neg b)) (D.neg (D.mul a b))
    (Eq.trans (Eq.symm (D.distrib_l a b (D.neg b)))
      (Eq.trans (congrArg (D.mul a) (D.add_neg b))
        (Eq.trans (ElemSemiring.mul_zero D.toElemSemiring a)
          (Eq.symm (D.add_neg (D.mul a b))))))

theorem neg_mul {R : Type u} (D : ElemDomain R) (a b : R) :
    D.mul (D.neg a) b = D.neg (D.mul a b) :=
  D.add_left_cancel (D.mul a b) (D.mul (D.neg a) b) (D.neg (D.mul a b))
    (Eq.trans (Eq.symm (D.distrib_r a (D.neg a) b))
      (Eq.trans (congrArg (fun z => D.mul z b) (D.add_neg a))
        (Eq.trans (ElemSemiring.zero_mul D.toElemSemiring b)
          (Eq.symm (D.add_neg (D.mul a b))))))

theorem sub_eq_zero_iff {R : Type u} (D : ElemDomain R) (a b : R) :
    sub D a b = D.zero ↔ a = b :=
  ⟨fun h =>
     D.add_left_cancel (D.neg b) a b
       (Eq.trans (D.add_comm (D.neg b) a)
         (Eq.trans h (Eq.trans (Eq.symm (D.add_neg b)) (D.add_comm b (D.neg b))))),
   fun h => Eq.trans (congrArg (fun z => sub D z b) h) (D.add_neg b)⟩

/-- Dual All-or-Nothing Cliffs in Any Integral Domain:
    1. Input-Distinction Cliff: every `m ≠ 0` preserves ALL input distinctions,
       while `0` eliminates ALL input distinctions.
    2. Input-Displacement Cliff: `1` displaces NO input, while every `m ≠ 1`
       displaces EVERY nonzero input (fixing only `0`). -/
theorem all_or_nothing_cliffs_in_domain {R : Type u} (D : ElemDomain R) :
    (D.one ≠ D.zero) ∧
    (∀ m : R, m ≠ D.zero → ∀ x y : R, x ≠ y → D.mul m x ≠ D.mul m y) ∧
    (∀ x y : R, D.mul D.zero x = D.mul D.zero y) ∧
    (∀ x : R, D.mul D.one x = x) ∧
    (∀ m : R, m ≠ D.one → ∀ x : R, x ≠ D.zero → D.mul m x ≠ x) :=
  ⟨D.one_ne_zero,
   fun m hm x y hxy heq =>
     have hprod : D.mul m (sub D x y) = D.zero :=
       Eq.trans (D.distrib_l m x (D.neg y))
         (Eq.trans (congrArg (D.add (D.mul m x)) (mul_neg D m y))
           (Eq.trans (congrArg (fun z => D.add z (D.neg (D.mul m y))) heq)
             (D.add_neg (D.mul m y))))
     match D.no_zero_div m (sub D x y) hprod with
     | Or.inl hm0 => hm hm0
     | Or.inr hs0 => hxy ((sub_eq_zero_iff D x y).mp hs0),
   fun x y =>
     Eq.trans (ElemSemiring.zero_mul D.toElemSemiring x)
       (Eq.symm (ElemSemiring.zero_mul D.toElemSemiring y)),
   D.one_mul,
   fun m hm1 x hx0 heq =>
     have hneg1x : D.mul (D.neg D.one) x = D.neg x :=
       Eq.trans (neg_mul D D.one x) (congrArg D.neg (D.one_mul x))
     have hprod : D.mul (sub D m D.one) x = D.zero :=
       Eq.trans (D.distrib_r m (D.neg D.one) x)
         (Eq.trans (congrArg (D.add (D.mul m x)) hneg1x)
           (Eq.trans (congrArg (fun z => D.add z (D.neg x)) heq) (D.add_neg x)))
     match D.no_zero_div (sub D m D.one) x hprod with
     | Or.inl hs0 => hm1 ((sub_eq_zero_iff D m D.one).mp hs0)
     | Or.inr hz  => hx0 hz⟩

end ElemDomain

/-! ## 5. Extension to Abstract Identity, Occurrence, and Unbounded Time -/

/-- Complete invariance of an abstract identity `u` across expressions (`∀ e, q e = u`)
    requires no second occurrence to be expressed (`q e₀ = u`), remains identical
    across all expressions, and isolates any `e₁ ≠ e₂` as pure occurrence distinction
    unrecoverable from content alone. -/
theorem invariant_identity_isolates_occurrence_distinction {O : Type u} {C : Type v}
    (q : O → C) (u : C) (hq : ∀ e : O, q e = u) (e₀ : O) :
    q e₀ = u ∧
    (∀ e₁ e₂ : O, q e₁ = q e₂) ∧
    (∀ e₁ e₂ : O, e₁ ≠ e₂ → ¬ ∃ g : C → O, g (q e₁) = e₁ ∧ g (q e₂) = e₂) :=
  ⟨hq e₀,
   fun e₁ e₂ => Eq.trans (hq e₁) (Eq.symm (hq e₂)),
   fun e₁ e₂ hne ⟨g, hg₁, hg₂⟩ =>
     hne (Eq.trans (Eq.symm hg₁)
       (Eq.trans (congrArg g (Eq.trans (hq e₁) (Eq.symm (hq e₂)))) hg₂))⟩

def orbit {X : Type u} (S : X → X) (x₀ : X) : Nat → X
  | 0     => x₀
  | k + 1 => S (orbit S x₀ k)

theorem orbit_injective {X : Type u} (S : X → X) (x₀ : X)
    (hinj  : ∀ x y : X, S x = S y → x = y)
    (horig : ∀ x : X, S x ≠ x₀) :
    ∀ m n : Nat, orbit S x₀ m = orbit S x₀ n → m = n
  | 0,     0,     _ => rfl
  | 0,     n + 1, h => False.elim (horig (orbit S x₀ n) (Eq.symm h))
  | m + 1, 0,     h => False.elim (horig (orbit S x₀ m) h)
  | m + 1, n + 1, h => congrArg Nat.succ (orbit_injective S x₀ hinj horig m n (hinj _ _ h))

/-- Complete absence of incoming predecessors at an origin `x₀` (`∀ x, S x ≠ x₀`)
    under collision-free stepping necessarily establishes strict distinction across
    all elapsed step counts (`m ≠ n → orbit S x₀ m ≠ orbit S x₀ n`). -/
theorem origin_absence_establishes_unbounded_time_distinction {X : Type u}
    (S : X → X) (x₀ : X)
    (hinj  : ∀ x y : X, S x = S y → x = y)
    (horig : ∀ x : X, S x ≠ x₀)
    (m n : Nat) (hmn : m ≠ n) :
    orbit S x₀ m ≠ orbit S x₀ n :=
  fun heq => hmn (orbit_injective S x₀ hinj horig m n heq)

end InvariantMechanics.SingularDistinction

#print axioms InvariantMechanics.SingularDistinction.absence_establishes_separation
#print axioms InvariantMechanics.SingularDistinction.general_riddle_unique_identification
#print axioms InvariantMechanics.SingularDistinction.indivisible_unity_constitutes_distinction
#print axioms InvariantMechanics.SingularDistinction.single_occurrence_unity_distinction_and_order
#print axioms InvariantMechanics.SingularDistinction.unital_eraser_self_absorbing_and_unique
#print axioms InvariantMechanics.SingularDistinction.ElemSemiring.multiplier_riddle_and_unity_duality
#print axioms InvariantMechanics.SingularDistinction.ElemSemiring.zero_times_one_asymmetric_roles
#print axioms InvariantMechanics.SingularDistinction.ElemSemiring.six_simultaneous_consequences_of_zero_mul
#print axioms InvariantMechanics.SingularDistinction.ElemDomain.all_or_nothing_cliffs_in_domain
#print axioms InvariantMechanics.SingularDistinction.invariant_identity_isolates_occurrence_distinction
#print axioms InvariantMechanics.SingularDistinction.origin_absence_establishes_unbounded_time_distinction
