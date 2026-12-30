/-!
# The Gödel Mirror, Bounded Domains, Retained-Reference Consistency, and Two-Channel Occurrences

Foundational zero-dependency formalization establishing:
- twin proof-annihilation of `Nothing` and `UnboundedProvability`, together with
  `defining_is_bounding` under any strict advance relation;
- single-slot exclusion, forced domain separation of opposite valuations at one
  instant (`d₁ ≠ d₂`), non-overwriting slot separation, the 3-state latitude
  threshold, and the 1-line general self-reference horizon;
- Tarski single-domain collapse vs. Gödel I bounded domain separation, Gödel II
  meta-domain separation (`M ≠ S`) via constructive Hilbert–Bernays–Löb
  derivability, and the retained-reference pair bridge encoding `Con(S)` inside
  the unreduced denominator `(1, 2)` vs. `(2, 4)` at fixed scalar reading `1/2`;
- Law 0 two-channel occurrence (`N`) vs. distinct content (`M`) update trichotomy
  (`(0, 1)` excluded), `M + K = N` conservation with monotone collision defect,
  simultaneous `1 + 1 = 2` and `1 + 0 = 1` under repetition, and impossibility of
  recovering occurrence identity from content alone.

## Implementation Notes

Written strictly in Lean 4 Core (`Init` prelude only) with zero imports, zero
tactics, zero `sorry`, zero `Nat.` library lemmas, and zero reliance on
`Classical.choice`, `propext`, or `Quot.sound`.
-/

universe u v

namespace InvariantMechanics.GodelMirrorAndOccurrences

/-! ## 1. Twin Proof-Annihilation and Defining-Is-Bounding -/

/-- Total absence of any present entity on `α`. -/
def Nothing {α : Type u} (Present : α → Prop) : Prop :=
  ∀ x : α, ¬ Present x

/-- Proper two-sided bounded distinction: inhabited inside and inhabited outside. -/
def BoundedDistinction {α : Type u} (D : α → Prop) : Prop :=
  (∃ a : α, D a) ∧ (∃ b : α, ¬ D b)

/-- Unrestricted provability of every proposition. -/
def UnboundedProvability {α : Type u} (Proves : α → Prop → Prop) : Prop :=
  ∀ φ : Prop, ∃ q : α, Proves q φ

/-- Twin Proof-Annihilation: in any sound proof relation whose proofs must be
    present and which excludes `False`, neither `Nothing` nor
    `UnboundedProvability` admits a proof. -/
theorem twin_proof_annihilation {α : Type u}
    (Present : α → Prop) (Proves : α → Prop → Prop)
    (h_pres  : ∀ p φ, Proves p φ → Present p)
    (h_sound : ∀ p φ, Proves p φ → φ)
    (h_excl  : ¬ ∃ p : α, Proves p False) :
    (¬ ∃ p : α, Proves p (Nothing Present)) ∧
    (¬ ∃ p : α, Proves p (UnboundedProvability Proves)) :=
  ⟨fun ⟨p, hp⟩ =>
     h_sound p (Nothing Present) hp p (h_pres p (Nothing Present) hp),
   fun ⟨p, hp⟩ =>
     h_excl (h_sound p (UnboundedProvability Proves) hp False)⟩

/-- Defining Is Bounding: under strict advance (`∀ x, lt x (step x)`), any
    inhabited predicate bounded above by `B` excludes `step B`, enforcing
    `BoundedDistinction` and refuting universal saturation (`∀ x, Defined x`). -/
theorem defining_is_bounding {X : Type u}
    (lt : X → X → Prop) (step : X → X)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_trans  : ∀ a b c, lt a b → lt b c → lt a c)
    (h_step   : ∀ x, lt x (step x))
    (Defined  : X → Prop) (x₀ B : X)
    (h_inhab  : Defined x₀)
    (h_bound  : ∀ x, Defined x → x = B ∨ lt x B) :
    ¬ Defined (step B) ∧ BoundedDistinction Defined ∧ ¬ (∀ x : X, Defined x) :=
  have h_out : ¬ Defined (step B) :=
    fun h_def =>
      match h_bound (step B) h_def with
      | Or.inl h_eq => h_irrefl B (Eq.mp (congrArg (lt B) h_eq) (h_step B))
      | Or.inr h_lt => h_irrefl B (h_trans B (step B) B (h_step B) h_lt)
  ⟨h_out, ⟨⟨x₀, h_inhab⟩, ⟨step B, h_out⟩⟩, fun h_all => h_out (h_all (step B))⟩

/-! ## 2. Slot-Exclusion at 1 Time, 3-State Latitude Threshold, and Self-Reference Horizon -/

/-- One domain-slot `(d, t₀)` cannot hold `true` and `false` simultaneously. -/
theorem single_slot_exclusion {D : Type u} {T : Type v}
    (val : D → T → Bool) (d : D) (t₀ : T)
    (ht : val d t₀ = true) (hf : val d t₀ = false) : False :=
  have htf : true = false := Eq.trans (Eq.symm ht) hf
  nomatch htf

/-- Opposite valuations holding at 1 Time (`t₀`) force distinct domains (`d₁ ≠ d₂`). -/
theorem opposite_truths_at_one_time_force_distinct_domains {D : Type u} {T : Type v}
    (val : D → T → Bool) (d₁ d₂ : D) (t₀ : T)
    (h₁ : val d₁ t₀ = true) (h₂ : val d₂ t₀ = false) : d₁ ≠ d₂ :=
  fun h_eq =>
    single_slot_exclusion val d₂ t₀
      (Eq.trans (congrArg (fun d => val d t₀) (Eq.symm h_eq)) h₁) h₂

/-- Distinct states placed without overwrite (`read (slot x) = x`) force distinct slots. -/
theorem distinct_occupants_force_distinct_slots {X : Type u} {D : Type v}
    (slot : X → D) (read : D → X)
    (h_recover : ∀ x : X, read (slot x) = x)
    (x₁ x₂ : X) (h_ne : x₁ ≠ x₂) : slot x₁ ≠ slot x₂ :=
  fun h_same =>
    h_ne (Eq.trans (Eq.symm (h_recover x₁))
      (Eq.trans (congrArg read h_same) (h_recover x₂)))

/-- On 2 states (`Bool`), excluding at least one state leaves zero latitude for
    two distinct permitted alternatives. -/
theorem two_states_no_exclusion_with_choice (F : Bool → Prop)
    (h_excl : ∃ z : Bool, ¬ F z) :
    ¬ (∃ a b : Bool, a ≠ b ∧ F a ∧ F b) :=
  fun ⟨a, b, hne, ha, hb⟩ =>
    match h_excl with
    | ⟨z, hz⟩ =>
        match z, a, b, hne, ha, hb, hz with
        | false, false, _,     _,    ha', _,   hz' => hz' ha'
        | false, true,  false, _,    _,   hb', hz' => hz' hb'
        | false, true,  true,  hne', _,   _,   _   => hne' rfl
        | true,  true,  _,     _,    ha', _,   hz' => hz' ha'
        | true,  false, true,  _,    _,   hb', hz' => hz' hb'
        | true,  false, false, hne', _,   _,   _   => hne' rfl

/-- Minimal 3-state carrier (`{proved, refuted, undecided}`, matching `{0, 1, 2}`). -/
inductive TriState : Type where
  | proved
  | refuted
  | undecided

def decidableRegion : TriState → Prop
  | TriState.proved    => True
  | TriState.refuted   => True
  | TriState.undecided => False

/-- Three states is the exact minimum where a strict exclusion coexists with two
    distinct permitted states. -/
theorem three_states_exclusion_and_choice_coexist :
    (∃ z : TriState, ¬ decidableRegion z) ∧
    (∃ a b : TriState, a ≠ b ∧ decidableRegion a ∧ decidableRegion b) :=
  ⟨⟨TriState.undecided, fun h => h⟩,
   ⟨TriState.proved, TriState.refuted, (fun h => nomatch h), True.intro, True.intro⟩⟩

/-- General 1-line Self-Reference Horizon: any fixed-point-free opposition `σ`
    forbids total internal representation of the diagonal `x ↦ σ (E x x)`. -/
theorem self_reference_horizon {X : Type u} {Y : Type v}
    (E : X → X → Y) (σ : Y → Y) (h_no_fix : ∀ y : Y, σ y ≠ y) :
    ¬ (∃ a : X, ∀ x : X, E a x = σ (E x x)) :=
  fun ⟨a, ha⟩ => h_no_fix (E a a) (Eq.symm (ha a))

/-! ## 3. Tarski Collision, Gödel I & II Domain Separation, and Retained-Reference `Con(S)` -/

/-- Tarski Single-Domain Collapse: forcing `TrueP` and `ProvP` to coincide on one
    domain under diagonal self-reference derives `False`. -/
theorem tarski_single_domain_collapse {L : Type u}
    (TrueP ProvP : L → Prop) (G : L)
    (h_diag : TrueP G ↔ ¬ ProvP G)
    (h_same : ∀ p : L, TrueP p ↔ ProvP p) : False :=
  have h_not_t : ¬ TrueP G :=
    fun ht => (h_diag.mp ht) ((h_same G).mp ht)
  h_not_t (h_diag.mpr (fun hp => h_not_t ((h_same G).mpr hp)))

/-- Gödel I Bounded Domain Separation: soundness resolves diagonal self-reference
    at 1 Time by separating `TrueP ≠ ProvP` and enforcing an undecided exterior. -/
theorem godel_first_domain_separation {L : Type u}
    (TrueP ProvP : L → Prop) (neg : L → L) (G : L)
    (h_diag      : TrueP G ↔ ¬ ProvP G)
    (h_sound     : ∀ p : L, ProvP p → TrueP p)
    (h_sound_neg : ∀ p : L, ProvP (neg p) → ¬ TrueP p) :
    (TrueP G ∧ ¬ ProvP G) ∧
    (¬ ProvP G ∧ ¬ ProvP (neg G)) ∧
    (TrueP ≠ ProvP) ∧
    (¬ ∀ p : L, ProvP p ∨ ProvP (neg p)) ∧
    (∀ p₀ : L, ProvP p₀ → BoundedDistinction (fun p => ProvP p ∨ ProvP (neg p))) :=
  have h_not_prov : ¬ ProvP G := fun hp => (h_diag.mp (h_sound G hp)) hp
  have h_true     : TrueP G   := h_diag.mpr h_not_prov
  have h_not_ref  : ¬ ProvP (neg G) := fun href => h_sound_neg G href h_true
  have h_undec    : ¬ (ProvP G ∨ ProvP (neg G)) :=
    fun h_or =>
      match h_or with
      | Or.inl hp => h_not_prov hp
      | Or.inr hr => h_not_ref hr
  ⟨⟨h_true, h_not_prov⟩,
   ⟨h_not_prov, h_not_ref⟩,
   fun h_eq => h_not_prov (Eq.mp (congrArg (fun k : L → Prop => k G) h_eq) h_true),
   fun h_all => h_undec (h_all G),
   fun p₀ hp₀ => ⟨⟨p₀, Or.inl hp₀⟩, ⟨G, h_undec⟩⟩⟩

/-- Minimal Hilbert–Bernays–Löb derivability system (`MP`, `K`, `S`, `HBL1`–`HBL3`). -/
structure HBLSystem (L : Type u) where
  imp   : L → L → L
  bot   : L
  box   : L → L
  prov  : L → Prop
  mp    : ∀ {a b : L}, prov (imp a b) → prov a → prov b
  imp_K : ∀ a b : L, prov (imp a (imp b a))
  imp_S : ∀ a b c : L, prov (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
  hbl1  : ∀ {a : L}, prov a → prov (box a)
  hbl2  : ∀ a b : L, prov (imp (box (imp a b)) (imp (box a) (box b)))
  hbl3  : ∀ a : L, prov (imp (box a) (box (box a)))

def notL {L : Type u} (S : HBLSystem L) (a : L) : L :=
  S.imp a S.bot

def conS {L : Type u} (S : HBLSystem L) : L :=
  notL S (S.box S.bot)

theorem imp_trans {L : Type u} (S : HBLSystem L) {a b c : L}
    (hab : S.prov (S.imp a b)) (hbc : S.prov (S.imp b c)) :
    S.prov (S.imp a c) :=
  S.mp (S.mp (S.imp_S a b c) (S.mp (S.imp_K (S.imp b c) a) hbc)) hab

/-- Gödel II Internal Collapse: if `S` proves `Con(S)` internally, `S` proves `⊥`. -/
theorem godel_second_incompleteness_collapse {L : Type u} (S : HBLSystem L) (G : L)
    (h_fwd : S.prov (S.imp G (notL S (S.box G))))
    (h_bwd : S.prov (S.imp (notL S (S.box G)) G))
    (h_con : S.prov (conS S)) :
    S.prov S.bot :=
  let h1 := S.hbl1 h_fwd
  let h2 := S.mp (S.hbl2 G (notL S (S.box G))) h1
  let h3 := S.hbl2 (S.box G) S.bot
  let h4 := imp_trans S h2 h3
  let h_box_bot :=
    S.mp (S.mp (S.imp_S (S.box G) (S.box (S.box G)) (S.box S.bot)) h4) (S.hbl3 G)
  let h_not_boxG := imp_trans S h_box_bot h_con
  let h_G := S.mp h_bwd h_not_boxG
  S.mp h_not_boxG (S.hbl1 h_G)

/-- Any consistent `HBLSystem` certifying `Con(S)` must occupy a distinct meta-domain `M ≠ S`. -/
theorem consistency_certification_forces_meta_domain {L : Type u}
    (S M : HBLSystem L) (G : L)
    (h_fwd  : S.prov (S.imp G (notL S (S.box G))))
    (h_bwd  : S.prov (S.imp (notL S (S.box G)) G))
    (h_cons : ¬ S.prov S.bot)
    (h_M    : M.prov (conS S)) :
    M ≠ S :=
  fun h_eq =>
    h_cons (godel_second_incompleteness_collapse S G h_fwd h_bwd
      (Eq.mp (congrArg (fun X : HBLSystem L => X.prov (conS S)) h_eq) h_M))

/-- Unreduced natural-number active/reference pair `(active, ref)`. -/
structure RawNatPair : Type where
  active : Nat
  ref    : Nat

def doubleNat (n : Nat) : Nat := n + n

private def isTwoNat : Nat → Prop
  | 2 => True
  | _ => False

private def pairOfBool : Bool → RawNatPair
  | false => ⟨1, 2⟩
  | true  => ⟨2, 4⟩

/-- Retained-reference pair stream encoding stagewise consistency of `S`. -/
def consistencyPair (proofOfBotAt : Nat → Bool) (k : Nat) : RawNatPair :=
  pairOfBool (proofOfBotAt k)

private theorem pair_ratio_aux :
    ∀ b : Bool, doubleNat (pairOfBool b).active = (pairOfBool b).ref
  | false => rfl
  | true  => rfl

private theorem pair_ref_eq_two_iff_aux :
    ∀ b : Bool, (pairOfBool b).ref = 2 ↔ b = false
  | false => ⟨fun _ => rfl, fun _ => rfl⟩
  | true  =>
      ⟨fun h => False.elim (Eq.mp (congrArg isTwoNat (Eq.symm h)) True.intro),
       fun h => nomatch h⟩

/-- Retained-Reference Incompleteness Bridge: every stage `k` reduces to the
    exact same scalar ratio `1/2` (`2 * A_k = B_k`), while `Con(S)` is encoded
    strictly in the retained denominator (`∀ k, B_k = 2 ↔ ∀ k, proofOfBotAt k = false`). -/
theorem retained_reference_incompleteness_bridge (proofOfBotAt : Nat → Bool) :
    (∀ k : Nat,
      doubleNat (consistencyPair proofOfBotAt k).active =
        (consistencyPair proofOfBotAt k).ref) ∧
    ((∀ k : Nat, (consistencyPair proofOfBotAt k).ref = 2) ↔
      (∀ k : Nat, proofOfBotAt k = false)) :=
  ⟨fun k => pair_ratio_aux (proofOfBotAt k),
   ⟨fun h k => (pair_ref_eq_two_iff_aux (proofOfBotAt k)).mp (h k),
    fun h k => (pair_ref_eq_two_iff_aux (proofOfBotAt k)).mpr (h k)⟩⟩

/-! ## 4. Two-Channel Occurrence (`N`) vs. Content (`M`) and Collision Defect (`K`) -/

private def isZeroNat : Nat → Prop
  | 0 => True
  | _ => False

private theorem bool_true_ne_false (h : true = false) : False :=
  nomatch h

def b2n : Bool → Nat
  | false => 0
  | true  => 1

/-- Two-Channel Increment Trichotomy: single-occurrence adjunction permits only
    `(0, 0)`, `(1, 0)`, or `(1, 1)` and excludes `(0, 1)`. -/
theorem two_channel_increment_trichotomy :
    ∀ (isNewOcc isNewContent : Bool),
      (isNewOcc = false → isNewContent = false) →
      ((b2n isNewOcc, b2n isNewContent) = (0, 0) ∨
       (b2n isNewOcc, b2n isNewContent) = (1, 0) ∨
       (b2n isNewOcc, b2n isNewContent) = (1, 1)) ∧
      (b2n isNewOcc, b2n isNewContent) ≠ (0, 1)
  | false, false, _ =>
      ⟨Or.inl rfl,
       fun h => Eq.mp (congrArg isZeroNat (congrArg Prod.snd h)) True.intro⟩
  | false, true, h_dep =>
      False.elim (bool_true_ne_false (h_dep rfl))
  | true, false, _ =>
      ⟨Or.inr (Or.inl rfl),
       fun h => Eq.mp (congrArg isZeroNat (Eq.symm (congrArg Prod.fst h))) True.intro⟩
  | true, true, _ =>
      ⟨Or.inr (Or.inr rfl),
       fun h => Eq.mp (congrArg isZeroNat (Eq.symm (congrArg Prod.fst h))) True.intro⟩

/-- Tracked counts of raw occurrences `N`, distinct contents `M`, and collision defect `K`. -/
structure TwoChannelCounts : Type where
  occN    : Nat
  contM   : Nat
  defectK : Nat

def deltaDefect (isNewOcc isNewContent : Bool) : Nat :=
  match isNewOcc, isNewContent with
  | true,  false => 1
  | true,  true  => 0
  | false, _     => 0

def stepCounts (st : TwoChannelCounts) (isNewOcc isNewContent : Bool) : TwoChannelCounts :=
  ⟨st.occN + b2n isNewOcc,
   st.contM + b2n isNewContent,
   st.defectK + deltaDefect isNewOcc isNewContent⟩

private theorem succ_add (m : Nat) : ∀ k : Nat, Nat.succ m + k = Nat.succ (m + k)
  | 0     => rfl
  | k + 1 => congrArg Nat.succ (succ_add m k)

/-- Exact two-channel conservation `M + K = N` with non-decreasing collision defect `ΔK ∈ {0, 1}`. -/
theorem two_channel_conservation_and_monotone_defect (st : TwoChannelCounts)
    (h_inv : st.contM + st.defectK = st.occN) :
    ∀ (isNewOcc isNewContent : Bool),
      (isNewOcc = false → isNewContent = false) →
      (deltaDefect isNewOcc isNewContent = 0 ∨ deltaDefect isNewOcc isNewContent = 1) ∧
      (stepCounts st isNewOcc isNewContent).contM +
        (stepCounts st isNewOcc isNewContent).defectK =
        (stepCounts st isNewOcc isNewContent).occN
  | false, false, _ =>
      ⟨Or.inl rfl, h_inv⟩
  | false, true, h_dep =>
      False.elim (bool_true_ne_false (h_dep rfl))
  | true, false, _ =>
      ⟨Or.inr rfl, congrArg Nat.succ h_inv⟩
  | true, true, _ =>
      ⟨Or.inl rfl, Eq.trans (succ_add st.contM st.defectK) (congrArg Nat.succ h_inv)⟩

/-- Repeating one question (`e₁ ≠ e₂`, `q e₁ = q e₂`) realizes `1 + 1 = 2` on occurrences
    and `1 + 0 = 1` on distinct content simultaneously, while forbidding recovery of
    occurrence identity from content alone. -/
theorem repeated_question_two_channels_and_loss {O : Type u} {C : Type v}
    (q : O → C) (e₁ e₂ : O) (h_ne : e₁ ≠ e₂) (h_same_q : q e₁ = q e₂) :
    let st₀ : TwoChannelCounts := ⟨0, 0, 0⟩
    let st₁ : TwoChannelCounts := stepCounts st₀ true true
    let st₂ : TwoChannelCounts := stepCounts st₁ true false
    st₂.occN = 1 + 1 ∧
    st₂.occN = 2 ∧
    st₂.contM = 1 + 0 ∧
    st₂.contM = 1 ∧
    st₂.defectK = 1 ∧
    ¬ (∃ g : C → O, g (q e₁) = e₁ ∧ g (q e₂) = e₂) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   fun ⟨g, hg1, hg2⟩ =>
     h_ne (Eq.trans (Eq.symm hg1) (Eq.trans (congrArg g h_same_q) hg2))⟩

end InvariantMechanics.GodelMirrorAndOccurrences

#print axioms InvariantMechanics.GodelMirrorAndOccurrences.twin_proof_annihilation
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.defining_is_bounding
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.single_slot_exclusion
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.opposite_truths_at_one_time_force_distinct_domains
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.distinct_occupants_force_distinct_slots
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.two_states_no_exclusion_with_choice
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.three_states_exclusion_and_choice_coexist
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.self_reference_horizon
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.tarski_single_domain_collapse
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.godel_first_domain_separation
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.godel_second_incompleteness_collapse
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.consistency_certification_forces_meta_domain
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.retained_reference_incompleteness_bridge
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.two_channel_increment_trichotomy
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.two_channel_conservation_and_monotone_defect
#print axioms InvariantMechanics.GodelMirrorAndOccurrences.repeated_question_two_channels_and_loss
