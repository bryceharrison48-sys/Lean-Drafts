import Proofs.InvariantCorrespondence

/-!
# The Hypothetical Endless Line

A line is a type with a step `S` and its reversal `P`. The endless line is supposed only to
derive what would follow from it.

- `unmarked_point_not_identified`, `points_interchange`: with no end and no mark, no property
  of the line separates one point from another; `end_is_identified`: an end is identified.
- `one_mark_fixes_all`, `flip_exchanges_directions`, `zero_and_one_fix_all`: one mark fixes
  every point when steps keep their direction, and two adjacent marks fix the direction.
- `number_step`, `number_onto`, `number_once`, `numbering_forced`: a joined line with no end
  and no return is numbered by the whole numbers in exactly one way from any mark;
  `whole_numbers_are_such_a_line`: the conditions are consistent; `negation_is_a_flip`.
- `separate_lines_not_joined`, `loop_has_no_end`, `return_everywhere`: each condition is needed.
- `halved_line_is_such_a_line`: splitting every step in two gives such a line again.
- `no_direction_is_zero`, `marked_total_is_zero`, `no_total_without_mark`,
  `stage_is_count_times_center`: a total ignoring direction is `0`, and a total ignoring the
  starting point forces `1 = 0`.
-/

universe u

namespace InvariantMechanics.EndlessLine

/-! ## 1. Steps -/

/-- `k` steps from `x`. -/
def steps {X : Type u} (S : X → X) : Nat → X → X
  | 0,     x => x
  | k + 1, x => S (steps S k x)

/-- Any two points are joined by finitely many steps. -/
def Joined {X : Type u} (S : X → X) : Prop :=
  ∀ x y : X, ∃ k : Nat, steps S k x = y ∨ steps S k y = x

/-- No positive number of steps returns to its starting point. -/
def NeverReturns {X : Type u} (S : X → X) : Prop := ∀ (k : Nat) (x : X), steps S (k + 1) x ≠ x

/-- `S` has no end: every point has a next and a previous point. -/
def NoEnd {X : Type u} (S P : X → X) : Prop := (∀ x, P (S x) = x) ∧ (∀ x, S (P x) = x)

theorem steps_comm {X : Type u} (S : X → X) : ∀ (k : Nat) (x : X), steps S k (S x) = S (steps S k x)
  | 0,     _ => rfl
  | k + 1, x => congrArg S (steps_comm S k x)

theorem steps_add {X : Type u} (S : X → X) (a : Nat) :
    ∀ (b : Nat) (x : X), steps S (b + a) x = steps S b (steps S a x)
  | 0,     x => congrArg (fun k => steps S k x) (Nat.zero_add a)
  | b + 1, x => (congrArg (fun k => steps S k x) (Nat.succ_add b a)).trans
      (congrArg S (steps_add S a b x))

theorem steps_back {X : Type u} {S P : X → X} (h : ∀ x, P (S x) = x) :
    ∀ (k : Nat) (x : X), steps P k (steps S k x) = x
  | 0,     _ => rfl
  | k + 1, x => (steps_comm P k _).symm.trans
      ((congrArg (steps P k) (h _)).trans (steps_back h k x))

theorem steps_injective {X : Type u} {S P : X → X} (h : ∀ x, P (S x) = x) (k : Nat) {x y : X}
    (hxy : steps S k x = steps S k y) : x = y :=
  (steps_back h k x).symm.trans ((congrArg (steps P k) hxy).trans (steps_back h k y))

/-! ## 2. What an Unmarked Line Can Identify -/

/-- A reversible rearrangement of the line that keeps every step. -/
def Rearrangement {X : Type u} (S f : X → X) : Prop :=
  (∀ x, f (S x) = S (f x)) ∧ ∃ g : X → X, (∀ x, g (f x) = x) ∧ ∀ x, f (g x) = x

/-- A property the line itself determines: unchanged by every rearrangement. -/
def OfTheLine {X : Type u} (S : X → X) (Q : X → Prop) : Prop :=
  ∀ f : X → X, Rearrangement S f → ∀ x, Q x ↔ Q (f x)

private theorem steps_keep {X : Type u} {S P : X → X} (h : NoEnd S P) {Q : X → Prop}
    (hQ : OfTheLine S Q) : ∀ (k : Nat) (x : X), Q x ↔ Q (steps S k x)
  | 0,     _ => Iff.rfl
  | k + 1, x => (steps_keep h hQ k x).trans (hQ S ⟨fun _ => rfl, P, h.1, h.2⟩ (steps S k x))

/-- With no end, a property of the line held by some point is held by every point. -/
theorem unmarked_point_not_identified {X : Type u} {S P : X → X} (h : NoEnd S P)
    (hj : Joined S) (Q : X → Prop) (hQ : OfTheLine S Q) : (∃ x, Q x) → ∀ x, Q x :=
  fun ⟨x, hx⟩ y => match hj x y with
    | ⟨k, Or.inl e⟩ => e ▸ (steps_keep h hQ k x).mp hx
    | ⟨k, Or.inr e⟩ => (steps_keep h hQ k y).mpr (e.symm ▸ hx)

private theorem steps_rearrange {X : Type u} {S P : X → X} (h : NoEnd S P) (k : Nat) :
    Rearrangement S (steps S k) :=
  ⟨steps_comm S k, steps P k, steps_back h.1 k, steps_back h.2 k⟩

private theorem steps_rearrange_back {X : Type u} {S P : X → X} (h : NoEnd S P) (k : Nat) :
    Rearrangement S (steps P k) := by
  refine ⟨fun x => ?_, steps S k, steps_back h.2 k, steps_back h.1 k⟩
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg P ih).trans ((h.1 _).trans (h.2 _).symm)

/-- With no end, any point can take the place of any other. -/
theorem points_interchange {X : Type u} {S P : X → X} (h : NoEnd S P) (hj : Joined S) (x y : X) :
    ∃ f : X → X, Rearrangement S f ∧ f x = y :=
  match hj x y with
  | ⟨k, Or.inl e⟩ => ⟨steps S k, steps_rearrange h k, e⟩
  | ⟨k, Or.inr e⟩ => ⟨steps P k, steps_rearrange_back h k, e ▸ steps_back h.1 k y⟩

/-- An end is separated from the next point by a property of the line. -/
theorem end_is_identified {X : Type u} {S : X → X} (o : X) (ho : ∀ y, S y ≠ o) :
    ∃ Q : X → Prop, OfTheLine S Q ∧ Q o ∧ ¬ Q (S o) := by
  refine ⟨fun x => ∀ y, S y ≠ x, fun f ⟨hf, g, gf, fg⟩ x => ⟨fun h y e => ?_, fun h y e => ?_⟩,
    ho, fun h => h o rfl⟩
  · have e' : f (S (g y)) = f x := (hf (g y)).trans ((congrArg S (fg y)).trans e)
    exact h (g y) ((gf _).symm.trans ((congrArg g e').trans (gf x)))
  · exact h (f y) ((hf y).symm.trans (congrArg f e))

/-! ## 3. Marks -/

private theorem map_steps {X : Type u} {S f : X → X} (hf : ∀ x, f (S x) = S (f x)) :
    ∀ (k : Nat) (x : X), f (steps S k x) = steps S k (f x)
  | 0,     _ => rfl
  | k + 1, x => (hf _).trans (congrArg S (map_steps hf k x))

/-- A map keeping every step and one mark leaves every point in place. -/
theorem one_mark_fixes_all {X : Type u} {S P : X → X} (h : ∀ x, P (S x) = x) (hj : Joined S)
    (o : X) (f : X → X) (hf : ∀ x, f (S x) = S (f x)) (ho : f o = o) (x : X) : f x = x :=
  match hj o x with
  | ⟨k, Or.inl e⟩ => e ▸ (map_steps hf k o).trans (congrArg (steps S k) ho)
  | ⟨k, Or.inr e⟩ =>
      steps_injective h k ((map_steps hf k x).symm.trans ((congrArg f e).trans (ho.trans e.symm)))

/-- A map reversing every step and keeping one mark sends the next point to the previous one,
    which differs from it when the line never returns. -/
theorem flip_exchanges_directions {X : Type u} {S P : X → X} (h : NoEnd S P)
    (hn : NeverReturns S) (o : X) (f : X → X) (hf : ∀ x, f (S x) = P (f x)) (ho : f o = o) :
    f (S o) = P o ∧ P o ≠ S o :=
  ⟨(hf o).trans (congrArg P ho),
   fun e => hn 1 o ((congrArg S e).symm.trans (h.2 o))⟩

/-- Two adjacent marks leave every point in place under maps that keep or reverse steps. -/
theorem zero_and_one_fix_all {X : Type u} {S P : X → X} (h : NoEnd S P) (hj : Joined S)
    (hn : NeverReturns S) (o : X) (f : X → X)
    (hf : (∀ x, f (S x) = S (f x)) ∨ (∀ x, f (S x) = P (f x)))
    (h0 : f o = o) (h1 : f (S o) = S o) : ∀ x, f x = x :=
  match hf with
  | Or.inl hk => one_mark_fixes_all h.1 hj o f hk h0
  | Or.inr hr =>
      have hflip := flip_exchanges_directions h hn o f hr h0
      absurd (hflip.1.symm.trans h1) hflip.2

/-! ## 4. The Numbering Is Forced -/

/-- The point numbered `z` when `o` is marked zero. -/
def number {X : Type u} (S P : X → X) (o : X) : Int → X
  | Int.ofNat n   => steps S n o
  | Int.negSucc n => steps P (n + 1) o

theorem number_step {X : Type u} {S P : X → X} (h : ∀ x, S (P x) = x) (o : X) :
    ∀ z : Int, number S P o (z + 1) = S (number S P o z)
  | Int.ofNat _         => rfl
  | Int.negSucc 0       => (h o).symm
  | Int.negSucc (n + 1) => (h (steps P (n + 1) o)).symm

/-- Every point has a number. -/
theorem number_onto {X : Type u} {S P : X → X} (h : ∀ x, P (S x) = x) (hj : Joined S) (o x : X) :
    ∃ z : Int, number S P o z = x :=
  match hj o x with
  | ⟨k, Or.inl e⟩     => ⟨Int.ofNat k, e⟩
  | ⟨0, Or.inr e⟩     => ⟨Int.ofNat 0, e.symm⟩
  | ⟨k + 1, Or.inr e⟩ => ⟨Int.negSucc k, e ▸ steps_back h (k + 1) x⟩

private theorem steps_once {X : Type u} {S P : X → X} (h : ∀ x, P (S x) = x)
    (hn : NeverReturns S) (o : X) : ∀ m n : Nat, steps S m o = steps S n o → m = n
  | 0,     0,     _ => rfl
  | 0,     n + 1, e => absurd e.symm (hn n o)
  | m + 1, 0,     e => absurd e (hn m o)
  | m + 1, n + 1, e =>
      congrArg Nat.succ (steps_once h hn o m n ((h _).symm.trans ((congrArg P e).trans (h _))))

private theorem ahead_ne_behind {X : Type u} {S P : X → X} (h : ∀ x, S (P x) = x)
    (hn : NeverReturns S) (o : X) (m n : Nat) : steps S m o ≠ steps P (n + 1) o := fun e =>
  hn (n + m) o ((congrArg (fun k => steps S k o) (Nat.succ_add n m)).symm.trans
    ((steps_add S m (n + 1) o).trans
      ((congrArg (steps S (n + 1)) e).trans (steps_back h (n + 1) o))))

/-- No point has two numbers. -/
theorem number_once {X : Type u} {S P : X → X} (h : NoEnd S P) (hn : NeverReturns S) (o : X) :
    ∀ a b : Int, number S P o a = number S P o b → a = b
  | Int.ofNat m,   Int.ofNat n,   e => congrArg Int.ofNat (steps_once h.1 hn o m n e)
  | Int.negSucc m, Int.negSucc n, e =>
      have hnP : NeverReturns P := fun k x r => hn k x
        ((congrArg (steps S (k + 1)) r).symm.trans (steps_back h.2 (k + 1) x))
      congrArg Int.negSucc (Nat.succ.inj (steps_once h.2 hnP o (m + 1) (n + 1) e))
  | Int.ofNat m,   Int.negSucc n, e => absurd e (ahead_ne_behind h.2 hn o m n)
  | Int.negSucc n, Int.ofNat m,   e => absurd e.symm (ahead_ne_behind h.2 hn o m n)

/-- Any numbering that starts at the mark and follows the steps is `number`. -/
theorem numbering_forced {X : Type u} {S P : X → X} (h : ∀ x, P (S x) = x) (o : X) (g : Int → X)
    (hg : ∀ z, g (z + 1) = S (g z)) (h0 : g 0 = o) : ∀ z, g z = number S P o z := by
  have hback : ∀ n : Nat, g (Int.negSucc (n + 1)) = P (g (Int.negSucc n)) := fun n =>
    (h _).symm.trans (congrArg P (hg (Int.negSucc (n + 1))).symm)
  intro z
  match z with
  | Int.ofNat n =>
    induction n with
    | zero => exact h0
    | succ n ih => exact (hg (Int.ofNat n)).trans (congrArg S ih)
  | Int.negSucc n =>
    induction n with
    | zero => exact (h _).symm.trans (congrArg P ((hg (Int.negSucc 0)).symm.trans h0))
    | succ n ih => exact (hback n).trans (congrArg P ih)

/-! ## 5. The Conditions Are Consistent and Each Is Needed -/

/-- The whole number before `z`. -/
def previous : Int → Int
  | Int.ofNat 0       => Int.negSucc 0
  | Int.ofNat (n + 1) => Int.ofNat n
  | Int.negSucc n     => Int.negSucc (n + 1)

private theorem whole_no_end : NoEnd (fun z : Int => z + 1) previous :=
  ⟨fun z => match z with
     | Int.ofNat _ => rfl
     | Int.negSucc 0 => rfl
     | Int.negSucc (_ + 1) => rfl,
   fun z => match z with
     | Int.ofNat 0 => rfl
     | Int.ofNat (_ + 1) => rfl
     | Int.negSucc _ => rfl⟩

private theorem steps_from_zero : ∀ n : Nat, steps (fun z : Int => z + 1) n 0 = Int.ofNat n
  | 0     => rfl
  | n + 1 => congrArg (fun z : Int => z + 1) (steps_from_zero n)

private theorem steps_to_zero :
    ∀ n : Nat, steps (fun z : Int => z + 1) (n + 1) (Int.negSucc n) = 0
  | 0     => rfl
  | n + 1 => (steps_comm (fun z : Int => z + 1) (n + 1) (Int.negSucc (n + 1))).symm.trans
      (steps_to_zero n)

private theorem joined_of_mark {X : Type u} {S P : X → X} (h : ∀ x, P (S x) = x) (o : X)
    (ho : ∀ x, ∃ k, steps S k o = x ∨ steps S k x = o) : Joined S := by
  have far : ∀ (a b : Nat) (x y : X), steps S a x = steps S b y →
      ∃ k, steps S k x = y ∨ steps S k y = x := by
    intro a
    induction a with
    | zero => exact fun b x y e => ⟨b, Or.inr e.symm⟩
    | succ a ih =>
      intro b x y e
      match b with
      | 0 => exact ⟨a + 1, Or.inl e⟩
      | b + 1 => exact ih b x y ((h _).symm.trans ((congrArg P e).trans (h _)))
  intro x y
  match ho x, ho y with
  | ⟨a, Or.inl ex⟩, ⟨b, Or.inl ey⟩ =>
    refine far b a x y ?_
    rw [← ex, ← ey, ← steps_add, ← steps_add, Nat.add_comm]
  | ⟨a, Or.inl ex⟩, ⟨b, Or.inr ey⟩ =>
    exact ⟨a + b, Or.inr (by rw [steps_add, ey, ex])⟩
  | ⟨a, Or.inr ex⟩, ⟨b, Or.inl ey⟩ =>
    exact ⟨b + a, Or.inl (by rw [steps_add, ex, ey])⟩
  | ⟨a, Or.inr ex⟩, ⟨b, Or.inr ey⟩ => exact far a b x y (ex.trans ey.symm)

/-- The whole numbers with step `z + 1` meet all three conditions. -/
theorem whole_numbers_are_such_a_line :
    NoEnd (fun z : Int => z + 1) previous ∧ Joined (fun z : Int => z + 1) ∧
    NeverReturns (fun z : Int => z + 1) := by
  refine ⟨whole_no_end, joined_of_mark whole_no_end.1 0 fun z => ?_, fun k z e => ?_⟩
  · match z with
    | Int.ofNat n => exact ⟨n, Or.inl (steps_from_zero n)⟩
    | Int.negSucc n => exact ⟨n + 1, Or.inr (steps_to_zero n)⟩
  · have back : ∀ n, steps (fun z : Int => z + 1) n 0 = z → False := fun n h => by
      have e0 : steps (fun z : Int => z + 1) (k + 1) 0 = 0 := by
        apply steps_injective whole_no_end.1 n
        rw [← steps_add, Nat.add_comm, steps_add, h, e]
      exact nomatch (steps_from_zero (k + 1)).symm.trans e0
    match z with
    | Int.ofNat n => exact back n (steps_from_zero n)
    | Int.negSucc n =>
      have e0 : steps (fun z : Int => z + 1) (k + 1) 0 = 0 := by
        rw [← steps_to_zero n, ← steps_add, Nat.add_comm, steps_add, e]
      exact nomatch (steps_from_zero (k + 1)).symm.trans e0

/-- On the whole numbers, taking opposites reverses every step and keeps `0`. -/
theorem negation_is_a_flip : (∀ z : Int, -(z + 1) = previous (-z)) ∧ -(0 : Int) = 0 :=
  ⟨fun z => match z with
     | Int.ofNat 0 => rfl
     | Int.ofNat (_ + 1) => rfl
     | Int.negSucc 0 => rfl
     | Int.negSucc (_ + 1) => rfl, rfl⟩

/-- Two separate lines have no end and never return, but are not joined. -/
theorem separate_lines_not_joined :
    ¬ Joined (fun p : Bool × Int => (p.1, p.2 + 1)) := by
  have side : ∀ (k : Nat) (p : Bool × Int),
      (steps (fun p : Bool × Int => (p.1, p.2 + 1)) k p).1 = p.1 := by
    intro k p
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  intro h
  match h (true, 0) (false, 0) with
  | ⟨k, Or.inl e⟩ => exact nomatch (side k (true, 0)).symm.trans (congrArg Prod.fst e)
  | ⟨k, Or.inr e⟩ => exact nomatch (side k (false, 0)).symm.trans (congrArg Prod.fst e)

/-- A two-point loop is joined and has no end, but returns after two steps. -/
theorem loop_has_no_end : NoEnd not not ∧ Joined not ∧ ∀ b : Bool, steps not 2 b = b :=
  ⟨⟨fun b => match b with | true => rfl | false => rfl,
    fun b => match b with | true => rfl | false => rfl⟩,
   fun x y => match x, y with
     | true, true => ⟨0, Or.inl rfl⟩
     | true, false => ⟨1, Or.inl rfl⟩
     | false, true => ⟨1, Or.inl rfl⟩
     | false, false => ⟨0, Or.inl rfl⟩,
   fun b => match b with | true => rfl | false => rfl⟩

/-- A return after `p` steps from one point is a return after `p` steps from every point. -/
theorem return_everywhere {X : Type u} {S P : X → X} (h : ∀ x, P (S x) = x) (hj : Joined S)
    (p : Nat) (x : X) (hx : steps S p x = x) (y : X) : steps S p y = y := by
  have swap : ∀ (k : Nat) (z : X), steps S p (steps S k z) = steps S k (steps S p z) :=
    fun k z => by rw [← steps_add, ← steps_add, Nat.add_comm]
  match hj x y with
  | ⟨k, Or.inl e⟩ => rw [← e, swap, hx]
  | ⟨k, Or.inr e⟩ => exact steps_injective h k (by rw [← swap, e, hx])

/-! ## 6. Splitting the Steps -/

/-- Half a step: `(x, false)` is `x` and `(x, true)` is halfway to the next point. -/
def halfStep {X : Type u} (S : X → X) : X × Bool → X × Bool
  | (x, false) => (x, true)
  | (x, true)  => (S x, false)

/-- Half a step back. -/
def halfBack {X : Type u} (P : X → X) : X × Bool → X × Bool
  | (x, true)  => (x, false)
  | (x, false) => (P x, true)

/-- Two half steps are one step. -/
theorem two_half_steps {X : Type u} (S : X → X) (x : X) (b : Bool) :
    halfStep S (halfStep S (x, b)) = (S x, b) :=
  match b with
  | true  => rfl
  | false => rfl

private theorem even_half_steps {X : Type u} (S : X → X) :
    ∀ (k : Nat) (x : X) (b : Bool), steps (halfStep S) (k + k) (x, b) = (steps S k x, b)
  | 0,     _, _ => rfl
  | k + 1, x, b => by
      have e : (k + 1) + (k + 1) = (k + k) + 1 + 1 := congrArg Nat.succ (Nat.succ_add k k)
      rw [e]
      change halfStep S (halfStep S (steps (halfStep S) (k + k) (x, b))) = _
      rw [even_half_steps S k x b, two_half_steps]
      rfl

private theorem even_or_odd : ∀ n : Nat, ∃ k : Nat, n = k + k ∨ n = (k + k) + 1
  | 0     => ⟨0, Or.inl rfl⟩
  | n + 1 => match even_or_odd n with
    | ⟨k, Or.inl h⟩ => ⟨k, Or.inr (congrArg Nat.succ h)⟩
    | ⟨k, Or.inr h⟩ => ⟨k + 1, Or.inl ((congrArg Nat.succ h).trans
        (congrArg Nat.succ (Nat.succ_add k k)).symm)⟩

private theorem half_never_returns {X : Type u} {S : X → X} (hn : NeverReturns S) :
    NeverReturns (halfStep S) := by
  intro n (x, b) h
  match even_or_odd (n + 1) with
  | ⟨0, Or.inl e⟩ => exact nomatch e
  | ⟨k + 1, Or.inl e⟩ =>
    rw [e, even_half_steps] at h
    exact hn k x (congrArg Prod.fst h)
  | ⟨k, Or.inr e⟩ =>
    rw [e] at h
    have h' : halfStep S (steps (halfStep S) (k + k) (x, b)) = (x, b) := h
    rw [even_half_steps] at h'
    match b with
    | true => exact nomatch congrArg Prod.snd h'
    | false => exact nomatch congrArg Prod.snd h'

private theorem half_joined {X : Type u} {S P : X → X} (h : NoEnd S P) (hj : Joined S) :
    Joined (halfStep S) := by
  have hb : ∀ p, halfBack P (halfStep S p) = p := fun (x, b) => match b with
    | true => congrArg (fun z => (z, true)) (h.1 x)
    | false => rfl
  intro (x, a) (y, b)
  refine joined_of_mark hb (x, a) (fun (z, c) => ?_) (x, a) (y, b)
  have odd : ∀ (k : Nat) (u : X) (d : Bool),
      steps (halfStep S) ((k + k) + 1) (u, d) = halfStep S (steps S k u, d) :=
    fun k u d => congrArg (halfStep S) (even_half_steps S k u d)
  match a, c, hj x z with
  | true, true, ⟨k, Or.inl e⟩ => exact ⟨k + k, Or.inl (by rw [even_half_steps, e])⟩
  | true, true, ⟨k, Or.inr e⟩ => exact ⟨k + k, Or.inr (by rw [even_half_steps, e])⟩
  | false, false, ⟨k, Or.inl e⟩ => exact ⟨k + k, Or.inl (by rw [even_half_steps, e])⟩
  | false, false, ⟨k, Or.inr e⟩ => exact ⟨k + k, Or.inr (by rw [even_half_steps, e])⟩
  | false, true, ⟨k, Or.inl e⟩ => exact ⟨_, Or.inl ((odd k x false).trans (by rw [e]; rfl))⟩
  | false, true, ⟨0, Or.inr e⟩ =>
    exact ⟨_, Or.inl ((odd 0 x false).trans (congrArg (fun w => (w, true)) e.symm))⟩
  | false, true, ⟨k + 1, Or.inr e⟩ =>
    exact ⟨_, Or.inr ((odd k z true).trans (congrArg (fun w => (w, false)) e))⟩
  | true, false, ⟨k, Or.inr e⟩ => exact ⟨_, Or.inr ((odd k z false).trans (by rw [e]; rfl))⟩
  | true, false, ⟨0, Or.inl e⟩ =>
    exact ⟨_, Or.inr ((odd 0 z false).trans (congrArg (fun w => (w, true)) e.symm))⟩
  | true, false, ⟨k + 1, Or.inl e⟩ =>
    exact ⟨_, Or.inl ((odd k x true).trans (congrArg (fun w => (w, false)) e))⟩

/-- Splitting every step in two gives a line meeting the same three conditions. -/
theorem halved_line_is_such_a_line {X : Type u} {S P : X → X} (h : NoEnd S P) (hj : Joined S)
    (hn : NeverReturns S) :
    NoEnd (halfStep S) (halfBack P) ∧ Joined (halfStep S) ∧ NeverReturns (halfStep S) :=
  ⟨⟨fun (x, b) => match b with
      | true => congrArg (fun z => (z, true)) (h.1 x)
      | false => rfl,
    fun (x, b) => match b with
      | true => rfl
      | false => congrArg (fun z => (z, false)) (h.2 x)⟩,
   half_joined h hj, half_never_returns hn⟩

/-! ## 7. The Value of the Line -/

/-- When `1 + 1 ≠ 0`, a value equal to its own opposite is `0`. -/
theorem no_direction_is_zero {R : Type u} (D : SignedDomain R)
    (h2 : D.add D.one D.one ≠ D.zero) (T : R) (h : T = D.neg T) : T = D.zero :=
  (((SignedDomain.one_add_one_ne_zero_iff_unique_signless_zero D).mp h2).2 T).mp h

/-- A total unchanged by reversing direction is `0` on values opposite across the mark. -/
theorem marked_total_is_zero {R : Type u} (D : SignedDomain R)
    (h2 : D.add D.one D.one ≠ D.zero) (total : (Int → R) → R)
    (hext : ∀ f g : Int → R, (∀ z, f z = g z) → total f = total g)
    (hflip : ∀ f : Int → R, total (fun z => f (-z)) = total f)
    (hopp : ∀ f : Int → R, total (fun z => D.neg (f z)) = D.neg (total f))
    (v : Int → R) (hv : ∀ z, v (-z) = D.neg (v z)) : total v = D.zero :=
  no_direction_is_zero D h2 _ ((hflip v).symm.trans ((hext _ _ hv).trans (hopp v)))

/-- `1` from the mark onward and `0` before it. -/
def onward {R : Type u} (G : SignedRing R) : Int → R
  | Int.ofNat _   => G.one
  | Int.negSucc _ => G.zero

/-- `1` at the mark and `0` elsewhere. -/
def single {R : Type u} (G : SignedRing R) : Int → R
  | Int.ofNat 0       => G.one
  | Int.ofNat (_ + 1) => G.zero
  | Int.negSucc _     => G.zero

/-- When `1 ≠ 0`, no additive total independent of the starting point counts a single `1` as `1`. -/
theorem no_total_without_mark {R : Type u} (G : SignedRing R) (h10 : G.one ≠ G.zero) :
    ¬ ∃ total : (Int → R) → R,
      (∀ f g : Int → R, (∀ z, f z = g z) → total f = total g) ∧
      (∀ f : Int → R, total (fun z => f (z + 1)) = total f) ∧
      (∀ f g : Int → R, total (fun z => G.add (f z) (g z)) = G.add (total f) (total g)) ∧
      total (single G) = G.one := by
  intro ⟨total, hext, hshift, hadd, hone⟩
  have key : ∀ z : Int, onward G (z + 1) = G.add (onward G z) (single G (z + 1)) := fun z =>
    match z with
    | Int.ofNat _ => (G.add_zero G.one).symm
    | Int.negSucc 0 => (G.zero_add G.one).symm
    | Int.negSucc (_ + 1) => (G.add_zero G.zero).symm
  have h := (hshift (onward G)).symm.trans ((hext _ _ key).trans
    ((hadd (onward G) (fun z => single G (z + 1))).trans
      (congrArg (G.add (total (onward G))) ((hshift (single G)).trans hone))))
  exact h10 ((AddCancelSemiring.no_change_iff_zero G.toAddCancelSemiring _ _).mp h.symm)

/-- The sum of `c` and the first `n` pairs `c + k i`, `c - k i`. -/
def stageSum {R : Type u} (G : SignedRing R) (c : R) (k : Nat → R) : Nat → R
  | 0     => c
  | n + 1 => G.add (stageSum G c k n) (G.add (G.add c (k n)) (G.add c (G.neg (k n))))

/-- The number of points summed at stage `n`: one center and `n` pairs. -/
def stageCount {R : Type u} (G : SignedRing R) : Nat → R
  | 0     => G.one
  | n + 1 => G.add (stageCount G n) (G.add G.one G.one)

/-- Every stage sums to its number of points times its center. -/
theorem stage_is_count_times_center {R : Type u} (G : SignedRing R) (c : R) (k : Nat → R) :
    ∀ n : Nat, stageSum G c k n = G.mul (stageCount G n) c
  | 0     => (G.one_mul c).symm
  | n + 1 => by
      change G.add _ _ = G.mul (G.add _ _) c
      rw [stage_is_count_times_center G c k n, G.right_distrib, G.right_distrib, G.one_mul,
        G.add_assoc c, ← G.add_assoc (k n), G.add_comm (k n) c, G.add_assoc c (k n),
        G.add_neg, G.add_zero]

/-- Centered on `0`, every stage sums to `0`. -/
theorem stage_centered_on_zero {R : Type u} (G : SignedRing R) (k : Nat → R) (n : Nat) :
    stageSum G G.zero k n = G.zero :=
  (stage_is_count_times_center G G.zero k n).trans (G.mul_zero_forced _)

end InvariantMechanics.EndlessLine

#print axioms InvariantMechanics.EndlessLine.unmarked_point_not_identified
#print axioms InvariantMechanics.EndlessLine.points_interchange
#print axioms InvariantMechanics.EndlessLine.end_is_identified
#print axioms InvariantMechanics.EndlessLine.one_mark_fixes_all
#print axioms InvariantMechanics.EndlessLine.flip_exchanges_directions
#print axioms InvariantMechanics.EndlessLine.zero_and_one_fix_all
#print axioms InvariantMechanics.EndlessLine.number_step
#print axioms InvariantMechanics.EndlessLine.number_onto
#print axioms InvariantMechanics.EndlessLine.number_once
#print axioms InvariantMechanics.EndlessLine.numbering_forced
#print axioms InvariantMechanics.EndlessLine.whole_numbers_are_such_a_line
#print axioms InvariantMechanics.EndlessLine.negation_is_a_flip
#print axioms InvariantMechanics.EndlessLine.separate_lines_not_joined
#print axioms InvariantMechanics.EndlessLine.loop_has_no_end
#print axioms InvariantMechanics.EndlessLine.return_everywhere
#print axioms InvariantMechanics.EndlessLine.two_half_steps
#print axioms InvariantMechanics.EndlessLine.halved_line_is_such_a_line
#print axioms InvariantMechanics.EndlessLine.no_direction_is_zero
#print axioms InvariantMechanics.EndlessLine.marked_total_is_zero
#print axioms InvariantMechanics.EndlessLine.no_total_without_mark
#print axioms InvariantMechanics.EndlessLine.stage_is_count_times_center
#print axioms InvariantMechanics.EndlessLine.stage_centered_on_zero
