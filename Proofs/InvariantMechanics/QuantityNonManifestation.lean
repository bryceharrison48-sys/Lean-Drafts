/-!
# Operational Quantity Criteria and Non-Manifestation of Zero and Infinity

Foundational zero-dependency formalization establishing:
- zero-free positive counting (`PosNat`) simultaneously excluding `0` and `∞`,
  with `1` acting as an unentered origin singularity (`succ n ≠ one`);
- positive ratio pairs (`PosRatio`) collapsing every scale `(k, k)` and every
  self-division `p ÷ p` onto the Unity fiber `(1, 1)` (quotient singularity);
- inductive closure `ZeroGen` proving `{0}` under `+`, `-`, and arbitrary left
  or right multiplication never escapes `0`;
- five-part operational definition `IsManifestQuantity`, satisfied by Unity `1`
  and every finite reciprocal subdivision stage `u_k` (`u_k * B_k = 1`), and
  failed by `0` and every operational candidate `ω` for Infinity;
- reconciliation of everyday `0` notation (`a - a = 0`, `a - b = 0 ↔ a = b`,
  and nonzero injective radix scaling `b * d` for `10, 20`).

## Implementation Notes

Written strictly in Lean 4 Core (`Init` prelude only) with zero imports, zero
tactics, zero `sorry`, zero `Nat.` library lemmas, and zero reliance on
`Classical.choice`, `propext`, or `Quot.sound`.
-/

universe u

namespace InvariantMechanics.QuantityNonManifestation

/-! ## 1. Positive Quantities and Natural Singularities Prior to `0` -/

/-- Zero-free positive counting numbers (`1, 2, 3, ...`). -/
inductive PosNat : Type where
  | one  : PosNat
  | succ : PosNat → PosNat

namespace PosNat

/-- Positive addition on `PosNat`. -/
def add : PosNat → PosNat → PosNat
  | a, one    => succ a
  | a, succ b => succ (add a b)

/-- Positive multiplication on `PosNat`. -/
def mul : PosNat → PosNat → PosNat
  | a, one    => a
  | a, succ b => add (mul a b) a

/-- Left multiplicative identity `1 * a = a` on `PosNat`. -/
theorem one_mul : ∀ a : PosNat, mul one a = a
  | one    => rfl
  | succ a => congrArg succ (one_mul a)

/-- Origin singularity of positive counting: `1` has no positive predecessor. -/
theorem one_origin_singularity (n : PosNat) : succ n ≠ one :=
  fun h => nomatch h

/-- Constructive strict order on `PosNat`. -/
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

/-- Simultaneous additive exclusion of `0` and additive `∞` on `PosNat`. -/
theorem no_zero_and_no_add_infinity (a b : PosNat) : add a b ≠ a :=
  fun h => lt_irrefl a (Eq.mp (congrArg (Lt a) h) (lt_add_right a b))

/-- Simultaneous multiplicative exclusion of `0` and multiplicative `∞` on `PosNat`. -/
theorem no_zero_and_no_mul_infinity (a b : PosNat) : mul a (succ b) ≠ a :=
  fun h => lt_irrefl a (Eq.mp (congrArg (Lt a) h) (lt_add_left (mul a b) a))

end PosNat

/-- Zero-free positive ratio pairs `(num, den)`. -/
structure PosRatio : Type where
  num : PosNat
  den : PosNat

namespace PosRatio

def unity : PosRatio := ⟨PosNat.one, PosNat.one⟩

def twoPos : PosNat := PosNat.succ PosNat.one

/-- Cross-multiplication ratio equivalence `(a, b) ~ (c, d) ↔ a * d = c * b`. -/
def Equiv (p q : PosRatio) : Prop :=
  PosNat.mul p.num q.den = PosNat.mul q.num p.den

/-- Exact positive ratio division `(a, b) ÷ (c, d) = (a * d, c * b)`. -/
def div (p q : PosRatio) : PosRatio :=
  ⟨PosNat.mul p.num q.den, PosNat.mul q.num p.den⟩

/-- Unity quotient singularity in positive arithmetic: every self-division `p ÷ p`
    and every distinct positive scale `(k, k)` maps many-to-one onto Unity `(1, 1)`. -/
theorem unity_quotient_singularity :
    (∀ p : PosRatio, Equiv (div p p) unity) ∧
    (∀ k : PosNat, Equiv ⟨k, k⟩ unity) ∧
    ((⟨twoPos, twoPos⟩ : PosRatio) ≠ unity) :=
  ⟨fun p => Eq.symm (PosNat.one_mul (PosNat.mul p.num p.den)),
   fun k => Eq.symm (PosNat.one_mul k),
   fun h => PosNat.one_origin_singularity PosNat.one (congrArg PosRatio.num h)⟩

end PosRatio

/-! ## 2. Signed Arithmetic Domain, `ZeroGen`, and Operational Quantity Criteria -/

/-- Standard signed arithmetic domain (does not assume `1 ≠ 0` or `2 ≠ 0` upfront). -/
structure SignedArithDomain (R : Type u) where
  zero        : R
  one         : R
  add         : R → R → R
  neg         : R → R
  mul         : R → R → R
  add_assoc   : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm    : ∀ a b, add a b = add b a
  add_zero    : ∀ a, add a zero = a
  add_neg     : ∀ a, add a (neg a) = zero
  mul_assoc   : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul     : ∀ a, mul one a = a
  mul_one     : ∀ a, mul a one = a
  distrib_l   : ∀ x a b, mul x (add a b) = add (mul x a) (mul x b)
  distrib_r   : ∀ a b x, mul (add a b) x = add (mul a x) (mul b x)
  no_zero_div : ∀ a b, mul a b = zero → a = zero ∨ b = zero

namespace SignedArithDomain

def sub {R : Type u} (D : SignedArithDomain R) (a b : R) : R :=
  D.add a (D.neg b)

def two {R : Type u} (D : SignedArithDomain R) : R :=
  D.add D.one D.one

theorem zero_add {R : Type u} (D : SignedArithDomain R) (a : R) :
    D.add D.zero a = a :=
  Eq.trans (D.add_comm D.zero a) (D.add_zero a)

theorem neg_add {R : Type u} (D : SignedArithDomain R) (a : R) :
    D.add (D.neg a) a = D.zero :=
  Eq.trans (D.add_comm (D.neg a) a) (D.add_neg a)

theorem add_left_cancel {R : Type u} (D : SignedArithDomain R) (a b c : R)
    (h : D.add a b = D.add a c) : b = c :=
  Eq.trans (Eq.symm (zero_add D b))
    (Eq.trans (congrArg (fun z => D.add z b) (Eq.symm (neg_add D a)))
      (Eq.trans (D.add_assoc (D.neg a) a b)
        (Eq.trans (congrArg (D.add (D.neg a)) h)
          (Eq.trans (Eq.symm (D.add_assoc (D.neg a) a c))
            (Eq.trans (congrArg (fun z => D.add z c) (neg_add D a))
              (zero_add D c))))))

theorem no_change_iff_zero {R : Type u} (D : SignedArithDomain R) (a z : R) :
    D.add a z = a ↔ z = D.zero :=
  ⟨fun h => add_left_cancel D a z D.zero (Eq.trans h (Eq.symm (D.add_zero a))),
   fun hz => Eq.trans (congrArg (D.add a) hz) (D.add_zero a)⟩

theorem mul_zero {R : Type u} (D : SignedArithDomain R) (a : R) :
    D.mul a D.zero = D.zero :=
  (no_change_iff_zero D (D.mul a D.zero) (D.mul a D.zero)).mp
    (Eq.trans (Eq.symm (D.distrib_l a D.zero D.zero))
      (congrArg (D.mul a) (D.add_zero D.zero)))

theorem zero_mul {R : Type u} (D : SignedArithDomain R) (a : R) :
    D.mul D.zero a = D.zero :=
  (no_change_iff_zero D (D.mul D.zero a) (D.mul D.zero a)).mp
    (Eq.trans (Eq.symm (D.distrib_r D.zero D.zero a))
      (congrArg (fun z => D.mul z a) (D.add_zero D.zero)))

theorem neg_zero {R : Type u} (D : SignedArithDomain R) :
    D.neg D.zero = D.zero :=
  add_left_cancel D D.zero (D.neg D.zero) D.zero
    (Eq.trans (D.add_neg D.zero) (Eq.symm (D.add_zero D.zero)))

theorem mul_neg {R : Type u} (D : SignedArithDomain R) (a b : R) :
    D.mul a (D.neg b) = D.neg (D.mul a b) :=
  add_left_cancel D (D.mul a b) (D.mul a (D.neg b)) (D.neg (D.mul a b))
    (Eq.trans (Eq.symm (D.distrib_l a b (D.neg b)))
      (Eq.trans (congrArg (D.mul a) (D.add_neg b))
        (Eq.trans (mul_zero D a) (Eq.symm (D.add_neg (D.mul a b))))))

theorem two_mul_eq_add_self {R : Type u} (D : SignedArithDomain R) (x : R) :
    D.mul (two D) x = D.add x x :=
  Eq.trans (D.distrib_r D.one D.one x)
    (Eq.trans (congrArg (fun z => D.add z (D.mul D.one x)) (D.one_mul x))
      (congrArg (D.add x) (D.one_mul x)))

theorem sub_eq_zero_iff {R : Type u} (D : SignedArithDomain R) (a b : R) :
    sub D a b = D.zero ↔ a = b :=
  ⟨fun h =>
     add_left_cancel D (D.neg b) a b
       (Eq.trans (D.add_comm (D.neg b) a)
         (Eq.trans h (Eq.trans (Eq.symm (D.add_neg b)) (D.add_comm b (D.neg b))))),
   fun h => Eq.trans (congrArg (fun z => sub D z b) h) (D.add_neg b)⟩

/-- Inductive closure of `{0}` under `+`, `neg`, `-`, and left/right multiplication. -/
inductive ZeroGen {R : Type u} (D : SignedArithDomain R) : R → Prop where
  | base           : ZeroGen D D.zero
  | add  {x y : R} : ZeroGen D x → ZeroGen D y → ZeroGen D (D.add x y)
  | neg  {x : R}   : ZeroGen D x → ZeroGen D (D.neg x)
  | sub  {x y : R} : ZeroGen D x → ZeroGen D y → ZeroGen D (sub D x y)
  | mulL {a x : R} : ZeroGen D x → ZeroGen D (D.mul a x)
  | mulR {x a : R} : ZeroGen D x → ZeroGen D (D.mul x a)

/-- `{0}` closed under `+`, `-`, and arbitrary multiplication never generates a nonzero value. -/
theorem zeroGen_eq_zero {R : Type u} (D : SignedArithDomain R) {x : R}
    (h : ZeroGen D x) : x = D.zero :=
  ZeroGen.rec
    (motive := fun z _ => z = D.zero)
    rfl
    (fun {_ y} _ _ ihx ihy =>
      Eq.trans (congrArg (fun z => D.add z y) ihx) (Eq.trans (zero_add D y) ihy))
    (fun {_} _ ihx => Eq.trans (congrArg D.neg ihx) (neg_zero D))
    (fun {_ y} _ _ ihx ihy =>
      Eq.trans (congrArg (fun z => D.add z (D.neg y)) ihx)
        (Eq.trans (zero_add D (D.neg y))
          (Eq.trans (congrArg D.neg ihy) (neg_zero D))))
    (fun {a _} _ ihx => Eq.trans (congrArg (D.mul a) ihx) (mul_zero D a))
    (fun {_ a} _ ihx => Eq.trans (congrArg (fun z => D.mul z a) ihx) (zero_mul D a))
    h

/-- Five coupled operational criteria characterizing a manifested mathematical quantity `q`. -/
def IsManifestQuantity {R : Type u} (D : SignedArithDomain R) (q : R) : Prop :=
  (∀ a : R, D.add a q ≠ a) ∧
  (D.mul (two D) q ≠ q) ∧
  (q ≠ D.neg q) ∧
  (∃ r : R, D.mul q r = D.one ∧ D.mul r q = D.one) ∧
  (¬ ZeroGen D q)

/-- Every invertible element in a signed domain with `2 ≠ 0` satisfies `IsManifestQuantity`. -/
theorem invertible_is_manifest_quantity {R : Type u} (D : SignedArithDomain R)
    (h2 : two D ≠ D.zero) (q r : R)
    (hqr : D.mul q r = D.one) (hrq : D.mul r q = D.one) :
    IsManifestQuantity D q ∧ q ≠ D.zero :=
  have h10 : D.one ≠ D.zero :=
    fun h1 =>
      h2 (Eq.trans (congrArg (fun z => D.add z D.one) h1)
            (Eq.trans (zero_add D D.one) h1))
  have hq0 : q ≠ D.zero :=
    fun hz =>
      h10 (Eq.trans (Eq.symm hqr)
            (Eq.trans (congrArg (fun z => D.mul z r) hz) (zero_mul D r)))
  ⟨⟨fun a ha => hq0 ((no_change_iff_zero D a q).mp ha),
    fun hd =>
      hq0 ((no_change_iff_zero D q q).mp
            (Eq.trans (Eq.symm (two_mul_eq_add_self D q)) hd)),
    fun hneg =>
      have h2q : D.mul (two D) q = D.zero :=
        Eq.trans (two_mul_eq_add_self D q)
          (Eq.trans (congrArg (D.add q) hneg) (D.add_neg q))
      match D.no_zero_div (two D) q h2q with
      | Or.inl ht => h2 ht
      | Or.inr hz => hq0 hz,
    ⟨r, hqr, hrq⟩,
    fun hzg => hq0 (zeroGen_eq_zero D hzg)⟩,
   hq0⟩

/-- Unity `1` satisfies `IsManifestQuantity` whenever `2 ≠ 0`. -/
theorem unity_is_manifest_quantity {R : Type u} (D : SignedArithDomain R)
    (h2 : two D ≠ D.zero) : IsManifestQuantity D D.one :=
  (invertible_is_manifest_quantity D h2 D.one D.one
    (D.one_mul D.one) (D.one_mul D.one)).1

/-- Iterative reciprocal subdivision `u_k` (e.g., `0.1, 0.01, ...`). -/
def subdiv {R : Type u} (D : SignedArithDomain R) (r : R) : Nat → R
  | 0     => D.one
  | k + 1 => D.mul (subdiv D r k) r

/-- Paired container accumulation `B_k` (e.g., `10, 100, ...`). -/
def accum {R : Type u} (D : SignedArithDomain R) (b : R) : Nat → R
  | 0     => D.one
  | k + 1 => D.mul b (accum D b k)

theorem subdiv_recip_both {R : Type u} (D : SignedArithDomain R) (b r : R)
    (hrb : D.mul r b = D.one) (hbr : D.mul b r = D.one) :
    ∀ k : Nat,
      D.mul (subdiv D r k) (accum D b k) = D.one ∧
      D.mul (accum D b k) (subdiv D r k) = D.one
  | 0 => ⟨D.one_mul D.one, D.one_mul D.one⟩
  | k + 1 =>
      let ih := subdiv_recip_both D b r hrb hbr k
      ⟨Eq.trans (D.mul_assoc (subdiv D r k) r (D.mul b (accum D b k)))
         (Eq.trans
           (congrArg (D.mul (subdiv D r k))
             (Eq.trans (Eq.symm (D.mul_assoc r b (accum D b k)))
               (Eq.trans (congrArg (fun z => D.mul z (accum D b k)) hrb)
                 (D.one_mul (accum D b k)))))
           ih.1),
       Eq.trans (D.mul_assoc b (accum D b k) (D.mul (subdiv D r k) r))
         (Eq.trans
           (congrArg (D.mul b)
             (Eq.trans (Eq.symm (D.mul_assoc (accum D b k) (subdiv D r k) r))
               (Eq.trans (congrArg (fun z => D.mul z r) ih.2)
                 (D.one_mul r))))
           hbr)⟩

/-- Every finite subdivision stage `u_k` (such as `0.1, 0.01`) remains a manifested
    nonzero quantity and never reaches `0`. -/
theorem subdiv_is_manifest_quantity {R : Type u} (D : SignedArithDomain R)
    (h2 : two D ≠ D.zero) (b r : R)
    (hrb : D.mul r b = D.one) (hbr : D.mul b r = D.one) (k : Nat) :
    IsManifestQuantity D (subdiv D r k) ∧ subdiv D r k ≠ D.zero :=
  let hrec := subdiv_recip_both D b r hrb hbr k
  invertible_is_manifest_quantity D h2 (subdiv D r k) (accum D b k) hrec.1 hrec.2

/-- Arithmetic `0` fails every operational criterion of a manifested quantity. -/
theorem zero_fails_all_quantity_criteria {R : Type u} (D : SignedArithDomain R) :
    (∀ a : R, D.add a D.zero = a) ∧
    (D.mul (two D) D.zero = D.zero) ∧
    (D.zero = D.neg D.zero) ∧
    (D.one ≠ D.zero → ∀ r : R, D.mul D.zero r ≠ D.one) ∧
    ZeroGen D D.zero ∧
    ¬ IsManifestQuantity D D.zero :=
  ⟨D.add_zero,
   mul_zero D (two D),
   Eq.symm (neg_zero D),
   fun h10 r hr => h10 (Eq.trans (Eq.symm hr) (zero_mul D r)),
   ZeroGen.base,
   fun ⟨hadd, _, _, _, _⟩ => hadd D.zero (D.add_zero D.zero)⟩

private theorem all_zero_of_one_eq_zero {R : Type u} (D : SignedArithDomain R)
    (h10 : D.one = D.zero) (x : R) : x = D.zero :=
  Eq.trans (Eq.symm (D.mul_one x)) (Eq.trans (congrArg (D.mul x) h10) (mul_zero D x))

/-- Every operational candidate `ω` for Infinity either equals `0` (failing
    `IsManifestQuantity`) or collapses the entire carrier so no quantity can exist. -/
theorem operational_infinity_fails_manifestation {R : Type u}
    (D : SignedArithDomain R) (ω : R) :
    (D.add ω ω = ω → ω = D.zero ∧ ¬ IsManifestQuantity D ω) ∧
    (D.mul (two D) ω = ω → ω = D.zero ∧ ¬ IsManifestQuantity D ω) ∧
    (D.add ω D.one = ω → (∀ x : R, x = D.zero) ∧ (∀ q : R, ¬ IsManifestQuantity D q)) ∧
    (D.mul D.zero ω = D.one → (∀ x : R, x = D.zero) ∧ (∀ q : R, ¬ IsManifestQuantity D q)) :=
  have hz_not : ¬ IsManifestQuantity D D.zero := (zero_fails_all_quantity_criteria D).2.2.2.2.2
  ⟨fun h =>
     let h0 := (no_change_iff_zero D ω ω).mp h
     ⟨h0, fun hq => hz_not (Eq.mp (congrArg (IsManifestQuantity D) h0) hq)⟩,
   fun h =>
     let h0 := (no_change_iff_zero D ω ω).mp (Eq.trans (Eq.symm (two_mul_eq_add_self D ω)) h)
     ⟨h0, fun hq => hz_not (Eq.mp (congrArg (IsManifestQuantity D) h0) hq)⟩,
   fun h =>
     let hall := all_zero_of_one_eq_zero D ((no_change_iff_zero D ω D.one).mp h)
     ⟨hall, fun q hq => hz_not (Eq.mp (congrArg (IsManifestQuantity D) (hall q)) hq)⟩,
   fun h =>
     let hall := all_zero_of_one_eq_zero D (Eq.trans (Eq.symm h) (zero_mul D ω))
     ⟨hall, fun q hq => hz_not (Eq.mp (congrArg (IsManifestQuantity D) (hall q)) hq)⟩⟩

/-- Positional radix scaling (`10 = 10 * 1`, `20 = 10 * 2`). -/
def radixScale {R : Type u} (D : SignedArithDomain R) (b d : R) : R :=
  D.mul b d

/-- Everyday `0` reconciliation: `a - a = 0` records exact cancellation (`a - b = 0 ↔ a = b`),
    and positional `0` scaling (`b * d` for `b ≠ 0, d ≠ 0`) is nonzero and injective. -/
theorem cancellation_and_radix_scaling {R : Type u} (D : SignedArithDomain R) :
    (∀ a : R, sub D a a = D.zero) ∧
    (∀ a b : R, sub D a b = D.zero ↔ a = b) ∧
    (∀ b d : R, b ≠ D.zero → d ≠ D.zero → radixScale D b d ≠ D.zero) ∧
    (∀ b d₁ d₂ : R, b ≠ D.zero → radixScale D b d₁ = radixScale D b d₂ → d₁ = d₂) :=
  ⟨fun a => D.add_neg a,
   sub_eq_zero_iff D,
   fun b d hb hd hz =>
     match D.no_zero_div b d hz with
     | Or.inl hb0 => hb hb0
     | Or.inr hd0 => hd hd0,
   fun b d₁ d₂ hb heq =>
     have hdiff : D.mul b (sub D d₁ d₂) = D.zero :=
       Eq.trans (D.distrib_l b d₁ (D.neg d₂))
         (Eq.trans (congrArg (D.add (D.mul b d₁)) (mul_neg D b d₂))
           (Eq.trans (congrArg (fun z => D.add z (D.neg (D.mul b d₂))) heq)
             (D.add_neg (D.mul b d₂))))
     match D.no_zero_div b (sub D d₁ d₂) hdiff with
     | Or.inl hb0 => False.elim (hb hb0)
     | Or.inr hs0 => (sub_eq_zero_iff D d₁ d₂).mp hs0⟩

end SignedArithDomain

end InvariantMechanics.QuantityNonManifestation

#print axioms InvariantMechanics.QuantityNonManifestation.PosNat.one_origin_singularity
#print axioms InvariantMechanics.QuantityNonManifestation.PosNat.no_zero_and_no_add_infinity
#print axioms InvariantMechanics.QuantityNonManifestation.PosNat.no_zero_and_no_mul_infinity
#print axioms InvariantMechanics.QuantityNonManifestation.PosRatio.unity_quotient_singularity
#print axioms InvariantMechanics.QuantityNonManifestation.SignedArithDomain.zeroGen_eq_zero
#print axioms InvariantMechanics.QuantityNonManifestation.SignedArithDomain.invertible_is_manifest_quantity
#print axioms InvariantMechanics.QuantityNonManifestation.SignedArithDomain.unity_is_manifest_quantity
#print axioms InvariantMechanics.QuantityNonManifestation.SignedArithDomain.subdiv_is_manifest_quantity
#print axioms InvariantMechanics.QuantityNonManifestation.SignedArithDomain.zero_fails_all_quantity_criteria
#print axioms InvariantMechanics.QuantityNonManifestation.SignedArithDomain.operational_infinity_fails_manifestation
#print axioms InvariantMechanics.QuantityNonManifestation.SignedArithDomain.cancellation_and_radix_scaling
