/-!
# Zero & Infinity — Primitive Core Proofs (Bare Lean 4 Core)
Zero imports · Zero `sorry` · Zero custom axioms · Zero classical axioms.
-/

universe u

namespace ZeroAndInfinity

/-! ## 1. Pure Logic: Existence, Proof-Annihilation, Negation, and Strict Advance -/

/-- Any actual thing refutes total absence (`∀ x, ¬ Actual x`). -/
theorem exists_refutes_void {α : Type u} (Actual : α → Prop) (a : α) (ha : Actual a) :
    ¬ (∀ x, ¬ Actual x) :=
  fun h => h a ha

/-- Any proof system whose proofs are existing entities cannot soundly prove Global Void. -/
structure ProofCarrier (α : Type u) where
  Exists : α → Prop
  IsProofOf : α → Prop → Prop
  proof_exists : ∀ p φ, IsProofOf p φ → Exists p
  sound : ∀ p φ, IsProofOf p φ → φ

def GlobalVoid {α : Type u} (C : ProofCarrier α) : Prop :=
  ∀ x : α, ¬ C.Exists x

theorem no_proofs_in_void {α : Type u} (C : ProofCarrier α) (h : GlobalVoid C) :
    ¬ ∃ p φ, C.IsProofOf p φ :=
  fun ⟨p, φ, hp⟩ => h p (C.proof_exists p φ hp)

theorem cannot_prove_void {α : Type u} (C : ProofCarrier α) :
    ¬ ∃ p, C.IsProofOf p (GlobalVoid C) :=
  fun ⟨p, hp⟩ => C.sound p (GlobalVoid C) hp p (C.proof_exists p (GlobalVoid C) hp)

/-- On any nonempty carrier with truth-flipping negation, neither All-True nor All-False holds. -/
theorem negation_forbids_all_true_and_all_false {α : Type u} (a : α)
    (neg : α → α) (T : α → Prop) (hneg : ∀ x, T (neg x) ↔ ¬ T x) :
    (¬ ∀ x, T x) ∧ (¬ ∀ x, ¬ T x) :=
  ⟨fun hall => (hneg a).mp (hall (neg a)) (hall a),
   fun hnone => hnone (neg a) ((hneg a).mpr (hnone a))⟩

/-- Strict advance (`∀ x, lt x (S x)`) forbids any completed maximal element `M`. -/
theorem no_max_under_strict_advance {α : Type u} (lt : α → α → Prop) (S : α → α)
    (hirr : ∀ x, ¬ lt x x)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (hadv : ∀ x, lt x (S x)) :
    ¬ ∃ M, ∀ x, x = M ∨ lt x M :=
  fun ⟨M, hM⟩ =>
    match hM (S M) with
    | Or.inl heq => hirr M (Eq.mp (congrArg (lt M) heq) (hadv M))
    | Or.inr hlt => hirr M (htrans M (S M) M (hadv M) hlt)

/-! ## 2. Zero-Free Counting (`PosNat`: 1, 2, 3, ...) -/

/-- Pure positive counting numbers with no `0` constructor. -/
inductive PosNat : Type where
  | one  : PosNat
  | succ : PosNat → PosNat

namespace PosNat

def add : PosNat → PosNat → PosNat
  | a, one    => succ a
  | a, succ b => succ (add a b)

def mul : PosNat → PosNat → PosNat
  | a, one    => a
  | a, succ b => add (mul a b) a

inductive Lt : PosNat → PosNat → Prop where
  | base {a : PosNat}   : Lt a (succ a)
  | step {a b : PosNat} : Lt a b → Lt a (succ b)

theorem lt_trans {a b c : PosNat} (hab : Lt a b) : Lt b c → Lt a c
  | Lt.base     => Lt.step hab
  | Lt.step hbc => Lt.step (lt_trans hab hbc)

theorem lt_pred {a b : PosNat} : Lt (succ a) (succ b) → Lt a b
  | Lt.base   => Lt.base
  | Lt.step h => lt_trans Lt.base h

theorem lt_irrefl : ∀ a : PosNat, ¬ Lt a a
  | one,    h => nomatch h
  | succ a, h => lt_irrefl a (lt_pred h)

theorem lt_one_succ : ∀ a : PosNat, Lt one (succ a)
  | one    => Lt.base
  | succ a => Lt.step (lt_one_succ a)

theorem lt_succ_succ {a b : PosNat} : Lt a b → Lt (succ a) (succ b)
  | Lt.base   => Lt.base
  | Lt.step h => Lt.step (lt_succ_succ h)

theorem lt_add_right (a : PosNat) : ∀ b : PosNat, Lt a (add a b)
  | one    => Lt.base
  | succ b => Lt.step (lt_add_right a b)

theorem lt_add_left (a : PosNat) : ∀ b : PosNat, Lt b (add a b)
  | one    => lt_one_succ a
  | succ b => lt_succ_succ (lt_add_left a b)

/-- Simultaneous additive exclusion of `0` and additive `∞`: `a + b ≠ a`. -/
theorem no_zero_and_no_add_infinity (a b : PosNat) : add a b ≠ a :=
  fun h => lt_irrefl a (Eq.mp (congrArg (Lt a) h) (lt_add_right a b))

/-- Simultaneous multiplicative exclusion of `0` and multiplicative `∞`: `a * (b + 1) ≠ a`. -/
theorem no_zero_and_no_mul_infinity (a b : PosNat) : mul a (succ b) ≠ a :=
  fun h => lt_irrefl a (Eq.mp (congrArg (Lt a) h) (lt_add_left (mul a b) a))

/-- Open counting without a completed maximal element. -/
theorem no_max : (∀ n : PosNat, Lt n (succ n)) ∧ ¬ ∃ M : PosNat, ∀ n : PosNat, n = M ∨ Lt n M :=
  ⟨fun _ => Lt.base,
   no_max_under_strict_advance Lt succ lt_irrefl (fun _ _ _ => lt_trans) (fun _ => Lt.base)⟩

end PosNat

/-! ## 3. Elementary Arithmetic: Zero, Infinity Collapse, and the `1 + 1 = 2` Lock -/

/-- Standard elementary nonnegative arithmetic (does NOT assume `1 ≠ 0` in advance). -/
structure ElemArith (R : Type u) where
  zero : R
  one  : R
  add  : R → R → R
  mul  : R → R → R
  add_zero        : ∀ a, add a zero = a
  zero_add        : ∀ a, add zero a = a
  add_left_cancel : ∀ a b c, add a b = add a c → b = c
  one_mul         : ∀ a, mul one a = a
  mul_one         : ∀ a, mul a one = a
  mul_assoc       : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  distrib_l       : ∀ x a b, mul x (add a b) = add (mul x a) (mul x b)
  distrib_r       : ∀ a b x, mul (add a b) x = add (mul a x) (mul b x)

namespace ElemArith

/-- No-Change Identity: `a + z = a ↔ z = 0`. -/
theorem no_change_iff_zero {R : Type u} (A : ElemArith R) (a z : R) :
    A.add a z = a ↔ z = A.zero :=
  ⟨fun h => A.add_left_cancel a z A.zero (Eq.trans h (Eq.symm (A.add_zero a))),
   fun hz => Eq.trans (congrArg (A.add a) hz) (A.add_zero a)⟩

/-- Forced `a * 0 = 0` from `0 + 0 = 0`, cancellation, and distributivity (zero custom rules). -/
theorem mul_zero {R : Type u} (A : ElemArith R) (a : R) : A.mul a A.zero = A.zero :=
  (no_change_iff_zero A (A.mul a A.zero) (A.mul a A.zero)).mp
    (Eq.trans (Eq.symm (A.distrib_l a A.zero A.zero)) (congrArg (A.mul a) (A.add_zero A.zero)))

/-- Forced `0 * a = 0` from `0 + 0 = 0`, cancellation, and distributivity (zero custom rules). -/
theorem zero_mul {R : Type u} (A : ElemArith R) (a : R) : A.mul A.zero a = A.zero :=
  (no_change_iff_zero A (A.mul A.zero a) (A.mul A.zero a)).mp
    (Eq.trans (Eq.symm (A.distrib_r A.zero A.zero a)) (congrArg (fun z => A.mul z a) (A.add_zero A.zero)))

/-- Unique Universal Multiplicative Invariant: `(∀ a, x * a = x) ↔ x = 0`. -/
theorem unique_mul_invariant {R : Type u} (A : ElemArith R) (x : R) :
    (∀ a, A.mul x a = x) ↔ x = A.zero :=
  ⟨fun h => Eq.trans (Eq.symm (h A.zero)) (mul_zero A x),
   fun hx a => Eq.trans (congrArg (fun z => A.mul z a) hx) (Eq.trans (zero_mul A a) (Eq.symm hx))⟩

theorem all_zero_of_one_eq_zero {R : Type u} (A : ElemArith R) (h10 : A.one = A.zero) (x : R) :
    x = A.zero :=
  Eq.trans (Eq.symm (A.mul_one x)) (Eq.trans (congrArg (A.mul x) h10) (mul_zero A x))

private theorem two_mul_eq_add_self {R : Type u} (A : ElemArith R) (x : R) :
    A.mul (A.add A.one A.one) x = A.add x x :=
  Eq.trans (A.distrib_r A.one A.one x)
    (Eq.trans (congrArg (fun z => A.add z (A.mul A.one x)) (A.one_mul x))
      (congrArg (A.add x) (A.one_mul x)))

/-- Operational Collapse of Infinity to `0`:
    1. `ω + ω = ω ↔ ω = 0`
    2. `(1 + 1) * ω = ω ↔ ω = 0`
    3. `ω + 1 = ω → ∀ x, x = 0`
    4. `0 * ω = 1 → ∀ x, x = 0` -/
theorem infinity_collapses_to_zero {R : Type u} (A : ElemArith R) (ω : R) :
    (A.add ω ω = ω ↔ ω = A.zero) ∧
    (A.mul (A.add A.one A.one) ω = ω ↔ ω = A.zero) ∧
    (A.add ω A.one = ω → ∀ x, x = A.zero) ∧
    (A.mul A.zero ω = A.one → ∀ x, x = A.zero) :=
  ⟨no_change_iff_zero A ω ω,
   ⟨fun h => (no_change_iff_zero A ω ω).mp (Eq.trans (Eq.symm (two_mul_eq_add_self A ω)) h),
    fun h0 => Eq.trans (two_mul_eq_add_self A ω)
                (Eq.trans (congrArg (fun z => A.add z z) h0)
                  (Eq.trans (A.add_zero A.zero) (Eq.symm h0)))⟩,
   fun h => all_zero_of_one_eq_zero A ((no_change_iff_zero A ω A.one).mp h),
   fun h => all_zero_of_one_eq_zero A (Eq.trans (Eq.symm h) (zero_mul A ω))⟩

/-- Division-by-0 Split: reversing `0 * c = a` yields no solution (`a ≠ 0`) or every solution (`a = 0`). -/
theorem div_by_zero_split {R : Type u} (A : ElemArith R) :
    (∀ a, a ≠ A.zero → ∀ c, A.mul A.zero c ≠ a) ∧ (∀ c, A.mul A.zero c = A.zero) :=
  ⟨fun _ ha c hc => ha (Eq.trans (Eq.symm hc) (zero_mul A c)), zero_mul A⟩

/-- Reciprocal subdivision (`u_k * B_k = 1` conserved at every finite step `k`). -/
def subdiv {R : Type u} (A : ElemArith R) (r : R) : Nat → R
  | 0     => A.one
  | k + 1 => A.mul (subdiv A r k) r

def accum {R : Type u} (A : ElemArith R) (b : R) : Nat → R
  | 0     => A.one
  | k + 1 => A.mul b (accum A b k)

theorem recip_conserved {R : Type u} (A : ElemArith R) (b r : R) (hrb : A.mul r b = A.one) :
    ∀ k : Nat, A.mul (subdiv A r k) (accum A b k) = A.one
  | 0 => A.one_mul A.one
  | k + 1 =>
      Eq.trans (A.mul_assoc (subdiv A r k) r (A.mul b (accum A b k)))
        (Eq.trans
          (congrArg (A.mul (subdiv A r k))
            (Eq.trans (Eq.symm (A.mul_assoc r b (accum A b k)))
              (Eq.trans (congrArg (fun z => A.mul z (accum A b k)) hrb)
                (A.one_mul (accum A b k)))))
          (recip_conserved A b r hrb k))

/-- Nonnegative `1 + 1 = 2` Equivalence Lock: all 6 operational locks stand or fall with `1 ≠ 0`. -/
theorem one_plus_one_lock {R : Type u} (A : ElemArith R) :
    (A.add A.one A.one ≠ A.one ↔ A.one ≠ A.zero) ∧
    ((∀ ω, A.add ω A.one ≠ ω) ↔ A.one ≠ A.zero) ∧
    ((∀ ω, A.mul A.zero ω ≠ A.one) ↔ A.one ≠ A.zero) ∧
    (((∀ a, a ≠ A.zero → ∀ c, A.mul A.zero c ≠ a) ∧
      (A.zero ≠ A.one ∧ A.mul A.zero A.zero = A.mul A.zero A.one)) ↔ A.one ≠ A.zero) ∧
    ((∀ b r, A.mul r b = A.one → ∀ k, subdiv A r k ≠ A.zero) ↔ A.one ≠ A.zero) :=
  ⟨⟨fun h h10 => h ((no_change_iff_zero A A.one A.one).mpr h10),
    fun h h11 => h ((no_change_iff_zero A A.one A.one).mp h11)⟩,
   ⟨fun h h10 => h A.one ((no_change_iff_zero A A.one A.one).mpr h10),
    fun h10 ω h => h10 ((no_change_iff_zero A ω A.one).mp h)⟩,
   ⟨fun h h10 => h A.zero (Eq.trans (zero_mul A A.zero) (Eq.symm h10)),
    fun h10 ω h => h10 (Eq.trans (Eq.symm h) (zero_mul A ω))⟩,
   ⟨fun ⟨_, h01, _⟩ h10 => h01 (Eq.symm h10),
    fun h10 => ⟨(div_by_zero_split A).1,
                ⟨fun h01 => h10 (Eq.symm h01),
                 Eq.trans (zero_mul A A.zero) (Eq.symm (zero_mul A A.one))⟩⟩⟩,
   ⟨fun h => h A.one A.one (A.one_mul A.one) 0,
    fun h10 b r hrb k hz =>
      have h1 := recip_conserved A b r hrb k
      have h0 := Eq.trans (Eq.symm (congrArg (fun z => A.mul z (accum A b k)) hz)) h1
      h10 (Eq.trans (Eq.symm h0) (zero_mul A (accum A b k)))⟩⟩

/-- Value vs. Step-Count: multiplying from `0` keeps value fixed at `0` while steps advance by `+1`. -/
def runZeroChain {R : Type u} (A : ElemArith R) : List R → R × Nat → R × Nat
  | [],      st => st
  | m :: ms, st => runZeroChain A ms (A.mul st.1 m, st.2 + 1)

def revStepAdd {R : Type u} : Nat → List R → Nat
  | k, []      => k
  | k, _ :: ms => revStepAdd (k + 1) ms

theorem step_count_persists_at_zero {R : Type u} (A : ElemArith R) :
    ∀ (ms : List R) (k : Nat), runZeroChain A ms (A.zero, k) = (A.zero, revStepAdd k ms)
  | [],      _ => rfl
  | m :: ms, k =>
      Eq.trans
        (congrArg (fun z => runZeroChain A ms (z, k + 1)) (zero_mul A m))
        (step_count_persists_at_zero A ms (k + 1))

end ElemArith

/-! ## 4. Signed Arithmetic: Unique Signless `0` and `1 + 1 ≠ 0` Lock -/

/-- Minimal signed extension (adds `-a` and no zero divisors). -/
structure SignedArith (R : Type u) extends ElemArith R where
  neg : R → R
  add_neg : ∀ a, add a (neg a) = zero
  no_zero_div : ∀ a b, mul a b = zero → a = zero ∨ b = zero

namespace SignedArith

theorem neg_zero {R : Type u} (S : SignedArith R) : S.neg S.zero = S.zero :=
  S.add_left_cancel S.zero (S.neg S.zero) S.zero
    (Eq.trans (S.add_neg S.zero) (Eq.symm (S.add_zero S.zero)))

/-- Signed `1 + 1 ≠ 0` Equivalence Lock:
    `1 + 1 ≠ 0 ↔ +1 ≠ -1 ↔ (∃ x, x ≠ -x) ∧ (∀ x, x = -x ↔ x = 0)`. -/
theorem signed_one_plus_one_lock {R : Type u} (S : SignedArith R) :
    (S.add S.one S.one ≠ S.zero ↔ S.one ≠ S.neg S.one) ∧
    (S.add S.one S.one ≠ S.zero ↔ (∃ x, x ≠ S.neg x) ∧ (∀ x, x = S.neg x ↔ x = S.zero)) :=
  have hsign : S.add S.one S.one ≠ S.zero ↔ S.one ≠ S.neg S.one :=
    ⟨fun h2 hpn => h2 (Eq.trans (congrArg (S.add S.one) hpn) (S.add_neg S.one)),
     fun hpn h2 => hpn (S.add_left_cancel S.one S.one (S.neg S.one)
                          (Eq.trans h2 (Eq.symm (S.add_neg S.one))))⟩
  ⟨hsign,
   ⟨fun h2 =>
      ⟨⟨S.one, hsign.mp h2⟩,
       fun x =>
         ⟨fun hx =>
            have h2x : S.mul (S.add S.one S.one) x = S.zero :=
              Eq.trans (S.distrib_r S.one S.one x)
                (Eq.trans (congrArg (fun z => S.add z (S.mul S.one x)) (S.one_mul x))
                  (Eq.trans (congrArg (S.add x) (S.one_mul x))
                    (Eq.trans (congrArg (S.add x) hx) (S.add_neg x))))
            match S.no_zero_div (S.add S.one S.one) x h2x with
            | Or.inl hc  => False.elim (h2 hc)
            | Or.inr hx0 => hx0,
          fun hx0 => Eq.trans hx0 (Eq.trans (Eq.symm (neg_zero S)) (congrArg S.neg (Eq.symm hx0)))⟩⟩,
    fun ⟨⟨x, hxn⟩, _⟩ h2 =>
      hxn (S.add_left_cancel x x (S.neg x)
        (Eq.trans
          (Eq.symm (Eq.trans (S.distrib_r S.one S.one x)
            (Eq.trans (congrArg (fun z => S.add z (S.mul S.one x)) (S.one_mul x))
              (congrArg (S.add x) (S.one_mul x)))))
          (Eq.trans (congrArg (fun z => S.mul z x) h2)
            (Eq.trans (ElemArith.zero_mul S.toElemArith x) (Eq.symm (S.add_neg x))))))⟩⟩

end SignedArith

/-! ## 5. Axiom Audit (Every Theorem: Zero Axioms) -/

end ZeroAndInfinity
