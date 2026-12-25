module

public import Std

@[expose] public section

section -- Models

/-!
Both models use zero-based indices. A word is read from the tail toward
the head when forming the pair. The head labels the first subdiagonal
entry in the matrix and the first vertex on the path.
-/

namespace Signs

def pair : List Bool → Int × Int
  | [] => (1, 1)
  | s :: w => ((pair w).2, if s then (pair w).2 + (pair w).1 else (pair w).2 - (pair w).1)

def eps (s : Bool) : Int := if s then 1 else -1

theorem pair_tail (w : List Bool) : (pair w).1 = (pair w.tail).2 := by
  cases w <;> rfl

theorem pair_cons_value (s : Bool) (w : List Bool) :
    (pair (s :: w)).2 = (pair w).2 + eps s * (pair w.tail).2 := by
  cases s <;> simp [pair, pair_tail, eps, Int.sub_eq_add_neg]

private theorem pair_snoc_aux (s x : Bool) (w : List Bool) :
    (pair ((x :: w) ++ [s])).2 =
      (pair (x :: w)).2 + eps s * (pair (x :: w).dropLast).2 ∧
    (pair ((x :: w) ++ [s])).1 =
      (pair (x :: w)).1 + eps s * (pair (x :: w).dropLast).1 := by
  induction w generalizing x with
  | nil => cases s <;> cases x <;> decide
  | cons y w ih =>
    have h : (x :: y :: w).dropLast = x :: (y :: w).dropLast := by simp
    obtain ⟨ha, hb⟩ := ih y
    rw [h, List.cons_append]
    generalize y :: w = v at ha hb ⊢
    cases x <;> simp [pair, ha, hb, Int.mul_add, Int.mul_sub] <;> omega

theorem pair_snoc_value (w : List Bool) (s : Bool) :
    (pair (w ++ [s])).2 = (pair w).2 + eps s * (pair w.dropLast).2 := by
  cases w with
  | nil => cases s <;> decide
  | cons x w => exact (pair_snoc_aux s x w).1

/-- Reading the signs from either endpoint gives the same terminal value. -/
theorem pair_reverse_value (w : List Bool) : (pair w.reverse).2 = (pair w).2 := by
  suffices h : (pair w.reverse).2 = (pair w).2 ∧
      (pair w.tail.reverse).2 = (pair w.tail).2 from h.1
  induction w with
  | nil => decide
  | cons x w ih =>
    have hd : w.reverse.dropLast = w.tail.reverse := by cases w <;> simp
    rw [List.reverse_cons, pair_snoc_value, hd, pair_cons_value,
      List.tail_cons, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-! ## Determinants -/

/-- Only entries with both indices less than the requested order are used. -/
abbrev Entries := Nat → Nat → Int

/-- Omit the first row and column j. -/
def cut (A : Entries) (j : Nat) : Entries :=
  fun i k => A (i + 1) (if k < j then k else k + 1)

/-- Sum f(start), ..., f(start + count - 1). -/
def terms (f : Nat → Int) (start : Nat) : Nat → Int
  | 0 => 0
  | count + 1 => f start + terms f (start + 1) count

/-- The determinant of the leading square of order n, by first-row expansion. -/
def det : Nat → Entries → Int
  | 0, _ => 1
  | n + 1, A => terms (fun j => (-1 : Int)^j * A 0 j * det n (cut A j)) 0 (n + 1)

/-- Diagonal and superdiagonal equal to one. The subdiagonal is -eps. -/
def tri (w : List Bool) : Entries :=
  fun i j => if i = j ∨ i + 1 = j then 1
    else if i = j + 1 then -eps (w[j]?.getD true) else 0

private theorem terms_zero (f : Nat → Int) (a n : Nat)
    (h : ∀ j, a ≤ j → f j = 0) : terms f a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [terms, h a (Nat.le_refl _), ih (a + 1) (fun j hj => h j (by omega)), Int.zero_add]

private theorem det_zero_column (n : Nat) (A : Entries)
    (h : ∀ i, A i 0 = 0) : det (n + 1) A = 0 := by
  induction n generalizing A with
  | zero => simp [det, terms, h]
  | succ n ih =>
    rw [det]
    apply terms_zero
    intro j _
    cases j with
    | zero => simp [h]
    | succ j =>
      rw [ih (cut A (j + 1)) (by intro i; simp [cut, h]), Int.mul_zero]

private theorem det_first_column (n : Nat) (A : Entries)
    (h : ∀ i, A (i + 1) 0 = 0) : det (n + 1) A = A 0 0 * det n (cut A 0) := by
  cases n with
  | zero => simp [det, terms]
  | succ n =>
    rw [det, terms, Int.pow_zero, Int.one_mul]
    refine (congrArg (fun z => A 0 0 * det (n + 1) (cut A 0) + z) ?_).trans (Int.add_zero _)
    apply terms_zero
    intro j hj
    have h0 : ∀ i, cut A j i 0 = 0 := by
      intro i
      have hn : 0 < j := by omega
      simp [cut, hn, h]
    rw [det_zero_column n (cut A j) h0, Int.mul_zero]

private theorem cut_tri (w : List Bool) : cut (tri w) 0 = tri w.tail := by
  funext i j
  cases w <;> simp [cut, tri]

private theorem cut_twice (w : List Bool) :
    cut (cut (tri w) 1) 0 = tri w.tail.tail := by
  rw [← cut_tri w.tail, ← cut_tri w]
  funext i j
  simp [cut]

theorem det_tri_cons (s : Bool) (w : List Bool) :
    det (w.length + 2) (tri (s :: w)) =
      det (w.length + 1) (tri w) + eps s * det w.length (tri w.tail) := by
  have h : ∀ i, cut (tri (s :: w)) 1 (i + 1) 0 = 0 := by
    intro i
    simp [cut, tri]
  have h0 : tri (s :: w) 0 0 = 1 := by rfl
  have h1 : tri (s :: w) 0 1 = 1 := by rfl
  have h2 : cut (tri (s :: w)) 1 0 0 = -eps s := by rfl
  rw [det, terms, terms, det_first_column w.length _ h, h0, h1, h2, cut_tri, cut_twice]
  have rest : terms (fun j => (-1 : Int)^j * tri (s :: w) 0 j *
      det (w.length + 1) (cut (tri (s :: w)) j)) 2 w.length = 0 := by
    apply terms_zero
    intro j hj
    have hz : tri (s :: w) 0 j = 0 := by simp [tri]; omega
    rw [hz, Int.mul_zero, Int.zero_mul]
  rw [rest]
  simp [Int.neg_mul]

theorem determinant_eq (w : List Bool) : det (w.length + 1) (tri w) = (pair w).2 := by
  suffices h : det (w.length + 1) (tri w) = (pair w).2 ∧
      det w.length (tri w.tail) = (pair w).1 from h.1
  induction w with
  | nil => decide
  | cons s w ih =>
    rw [List.length_cons, det_tri_cons, ih.1, ih.2, List.tail_cons, ih.1]
    cases s <;> simp [pair, eps, Int.sub_eq_add_neg]

/-! ## Independent sets -/

/-- The bits record which vertices of the path are selected. -/
def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

theorem mem_masks (m : List Bool) (n : Nat) : m ∈ masks n ↔ m.length = n := by
  induction n generalizing m with
  | zero => simp [masks]
  | succ n ih =>
    cases m with
    | nil => simp [masks]
    | cons b m => cases b <;> simp [masks, ih]

theorem masks_nodup (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    rw [masks, List.nodup_append]
    have inj (b : Bool) : ((masks n).map (b :: ·)).Nodup := by
      simpa [List.Nodup, List.pairwise_map, ne_eq] using ih
    refine ⟨inj false, inj true, ?_⟩
    intro m hm k hk
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
    simp

/-- The independent-set condition: there is no adjacent pair of selected vertices. -/
def apart : List Bool → Bool
  | [] => true
  | true :: true :: _ => false
  | _ :: t => apart t

def independentMasks (n : Nat) := (masks n).filter apart

theorem mem_independentMasks (m : List Bool) (n : Nat) :
    m ∈ independentMasks n ↔ m.length = n ∧ apart m = true := by
  simp [independentMasks, mem_masks]

theorem independentMasks_nodup (n : Nat) : (independentMasks n).Nodup :=
  List.Pairwise.filter apart (masks_nodup n)

/-- Number of selected vertices bearing a minus sign. -/
def hits : List Bool → List Bool → Nat
  | s :: w, b :: m => if b && !s then hits w m + 1 else hits w m
  | _, _ => 0

/-- Sum over all independent sets of the path, with weight (-1)^hits. -/
def pathSum (w : List Bool) : Int :=
  ((independentMasks w.length).map (fun m => (-1 : Int)^hits w m)).sum

private def vote (w m : List Bool) := if apart m then (-1 : Int)^hits w m else 0

private theorem by_votes (w : List Bool) : pathSum w = ((masks w.length).map (vote w)).sum := by
  unfold pathSum independentMasks
  generalize masks w.length = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases h : apart m <;> simp [h, ih, vote]

private theorem vote_skip (s : Bool) (w m : List Bool) :
    vote (s :: w) (false :: m) = vote w m := by
  simp [vote, apart, hits]

private theorem vote_pick (s t : Bool) (w m : List Bool) :
    vote (s :: t :: w) (true :: false :: m) = eps s * vote w m := by
  cases s <;> cases h : apart m <;> simp [vote, apart, hits, h, eps, Int.pow_succ]

private theorem vote_adjacent (s t : Bool) (w m : List Bool) :
    vote (s :: t :: w) (true :: true :: m) = 0 := by
  simp [vote, apart]

private theorem sum_mul_votes (a : Int) (w : List Bool) (ms : List (List Bool)) :
    (ms.map (fun m => a * vote w m)).sum = a * (ms.map (vote w)).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih => simp [ih, Int.mul_add]

theorem pathSum_cons (s : Bool) (w : List Bool) :
    pathSum (s :: w) = pathSum w + eps s * pathSum w.tail := by
  simp only [by_votes, List.length_cons, masks, List.map_append, List.map_map, List.sum_append,
    Function.comp_def, vote_skip]
  congr 1
  cases w with
  | nil => cases s <;> decide
  | cons t w =>
    simp only [List.length_cons, List.tail_cons, masks, List.map_append, List.map_map,
      List.sum_append, Function.comp_def, vote_pick, vote_adjacent, sum_mul_votes]
    have hz (ms : List (List Bool)) : (ms.map (fun _ => (0 : Int))).sum = 0 := by
      induction ms with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    rw [hz, Int.add_zero]

theorem pathSum_eq (w : List Bool) : pathSum w = (pair w).2 := by
  suffices h : pathSum w = (pair w).2 ∧ pathSum w.tail = (pair w).1 from h.1
  induction w with
  | nil => decide
  | cons s w ih =>
    rw [pathSum_cons, ih.1, ih.2, List.tail_cons, ih.1]
    cases s <;> simp [pair, eps, Int.sub_eq_add_neg]

theorem determinant_path (w : List Bool) :
    det (w.length + 1) (tri w) = pathSum w := by
  rw [determinant_eq, pathSum_eq]

end Signs
end

section -- Fib

namespace Signs

def f : Nat → Int
  | 0 => 0
  | 1 => 1
  | n+2 => f n + f (n+1)

theorem f_pos : ∀ n : Nat, 0 < f (n+1)
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    rw [f]
    have h := f_pos n
    have k := f_pos (n+1)
    omega

theorem f_nonneg (n : Nat) : 0 ≤ f n := by
  cases n with
  | zero => decide
  | succ n => have := f_pos n; omega

end Signs
end

section -- Blocks

namespace Signs

/-- The two symmetric matrices, acting from the rightmost letter first. -/
def run : List Bool → Int × Int
  | [] => (1, 1)
  | false :: w => ((run w).1 + (run w).2, (run w).1)
  | true :: w => ((run w).2, (run w).1 + (run w).2)

def val (w : List Bool) : Int := (run w).1 + (run w).2

def Sorted (w : List Bool) : Prop :=
  w = List.replicate (w.count false) false ++ List.replicate (w.count true) true ∨
  w = List.replicate (w.count true) true ++ List.replicate (w.count false) false

namespace Blocks

/-- Coordinate bound with `a` copies of the preferred letter and `b` others. -/
def X (a b : Nat) : Int := f a * f (b+2) + f (a+1) * f (b+1)

def C (a b : Nat) : Int := f (a+1) * f (b+2) + f (a+2) * f (b+1)

theorem symmC (a b : Nat) : C a b = C b a := by
  unfold C
  grind

theorem stepX (a b : Nat) : X (a+1) b = C a b := rfl

theorem stepC (a b : Nat) : C (a+1) b = C a b + X a b := by
  unfold X C
  rw [show f (a+1+2) = f (a+1) + f (a+2) by rw [f],
      show f (a+2) = f a + f (a+1) by rw [f]]
  grind

theorem gap (a b : Nat) :
    X b (a+1) = X a b + 2 * (f (a+1) * f b) := by
  unfold X
  rw [show f (a+1+2) = f (a+1) + f (a+2) by rw [f],
      show f (a+2) = f a + f (a+1) by rw [f],
      show f (b+2) = f b + f (b+1) by rw [f]]
  grind

theorem fibSum (a b : Nat) :
    f (a+b+1) = f a * f b + f (a+1) * f (b+1) ∧
    f (a+b+2) = f (a+1) * f b + f (a+2) * f (b+1) := by
  induction a with
  | zero => simp [f]
  | succ a ih =>
    rw [Nat.succ_add]
    refine ⟨ih.2, ?_⟩
    rw [show f ((a+b).succ+2) = f (a+b+1) + f (a+b+2) by rw [f], ih.1, ih.2,
        show f (a.succ+2) = f (a+1) + f (a+2) by rw [f],
        show f (a+2) = f a + f (a+1) by rw [f]]
    grind

theorem formula (a b : Nat) : C a b = f (a+b+3) - f b * f a := by
  unfold C
  rw [show f (a+b+3) = f (a+1) * f (b+1) + f (a+2) * f (b+2) from (fibSum a (b+1)).2,
      show f (a+2) = f a + f (a+1) by rw [f],
      show f (b+2) = f b + f (b+1) by rw [f]]
  grind

/-- Simultaneous equality in the sum and one coordinate fixes the order of
the blocks. This strengthened induction hypothesis distinguishes all ties. -/
private def Track (p q : Bool) (w : List Bool) (a b : Nat) (x y : Int) : Prop :=
  x ≤ X a b ∧ y ≤ X b a ∧ x + y ≤ C a b ∧
  (x + y = C a b ↔ w = List.replicate a p ++ List.replicate b q ∨
                     w = List.replicate b q ++ List.replicate a p) ∧
  (x + y = C a b ∧ x = X a b ↔ w = List.replicate a p ++ List.replicate b q) ∧
  (x + y = C a b ∧ y = X b a ↔ w = List.replicate b q ++ List.replicate a p)

private theorem flipTrack {p q w a b x y} (h : Track p q w a b x y) :
    Track q p w b a y x := by
  obtain ⟨hx, hy, hs, he, ex, ey⟩ := h
  unfold Track
  rw [Int.add_comm y x, symmC b a]
  exact ⟨hy, hx, hs, he.trans or_comm, ey, ex⟩

private theorem prepend {p q w a b x y} (hpq : p ≠ q) (h : Track p q w a b x y) :
    Track p q (p :: w) (a+1) b (x+y) x := by
  obtain ⟨hx, _, hs, _, ex, _⟩ := h
  have lhs : p :: w = List.replicate (a+1) p ++ List.replicate b q ↔
      w = List.replicate a p ++ List.replicate b q := by
    simp [List.replicate_succ]
  have rhs : p :: w = List.replicate b q ++ List.replicate (a+1) p ↔
      b = 0 ∧ w = List.replicate a p ++ List.replicate b q := by
    cases b <;> simp [List.replicate_succ, hpq]
  have hb : x ≤ X b (a+1) ∧ (x = X b (a+1) ↔ b = 0 ∧ x = X a b) := by
    rw [gap]
    cases b with
    | zero => simp [f, hx]
    | succ b =>
      have ht := Int.mul_pos (f_pos a) (f_pos b)
      omega
  have he : x+y+x = C (a+1) b ↔ w = List.replicate a p ++ List.replicate b q := by
    rw [stepC, ← ex]
    omega
  refine ⟨hs, hb.1, by rw [stepC]; omega, ?_, ?_, ?_⟩
  · rw [he, lhs, rhs]
    exact ⟨Or.inl, fun e => e.elim id And.right⟩
  · rw [he, lhs, stepX]
    exact ⟨And.left, fun e => ⟨e, (ex.mpr e).1⟩⟩
  · rw [he, rhs, hb.2]
    exact ⟨fun e => ⟨e.2.1, e.1⟩, fun e => ⟨e.2, e.1, (ex.mpr e.2).2⟩⟩

private theorem track_all (w : List Bool) :
    Track false true w (w.count false) (w.count true) (run w).1 (run w).2 := by
  induction w with
  | nil => simp [Track, X, C, run, f]
  | cons p w ih =>
    cases p with
    | false => simpa [run, List.count_cons] using prepend (by decide : false ≠ true) ih
    | true =>
      simpa [run, List.count_cons, Int.add_comm (run w).2 (run w).1] using
        flipTrack (prepend (by decide : true ≠ false) (flipTrack ih))

private theorem countSum (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    cases p <;> simp <;> omega

end Blocks

open Blocks in
theorem block_bound (w : List Bool) :
    val w ≤ f (w.length + 3) - f (w.count true) * f (w.count false) := by
  rw [← countSum w, ← formula]
  exact (track_all w).2.2.1

open Blocks in
theorem block_eq (w : List Bool) :
    val w = f (w.length + 3) - f (w.count true) * f (w.count false) ↔ Sorted w := by
  rw [← countSum w, ← formula]
  exact (track_all w).2.2.2.1

open Blocks in
theorem joint_equality (w : List Bool) :
    (val w = C (w.count false) (w.count true) ∧ (run w).1 = X (w.count false) (w.count true) ↔
      w = List.replicate (w.count false) false ++ List.replicate (w.count true) true) ∧
    (val w = C (w.count false) (w.count true) ∧ (run w).2 = X (w.count true) (w.count false) ↔
      w = List.replicate (w.count true) true ++ List.replicate (w.count false) false) :=
  (track_all w).2.2.2.2

open Blocks in
theorem coord_bound (w : List Bool) :
    (run w).1 ≤ X (w.count false) (w.count true) ∧
    (run w).2 ≤ X (w.count true) (w.count false) :=
  ⟨(track_all w).1, (track_all w).2.1⟩

namespace Blocks

private theorem weighted {p q w a b x y} (h : Track p q w a b x y)
    (α β : Int) (hβ : 0 < β) (hα : β < α) :
    α * x + β * y ≤ β * C a b + (α-β) * X a b ∧
    (α * x + β * y = β * C a b + (α-β) * X a b ↔
      w = List.replicate a p ++ List.replicate b q) := by
  obtain ⟨hx, _, hs, _, ex, _⟩ := h
  have loss : β * C a b + (α-β) * X a b - (α * x + β * y) =
      β * (C a b - (x+y)) + (α-β) * (X a b - x) := by grind
  have h₁ := Int.mul_nonneg (show 0 ≤ β by omega) (show 0 ≤ C a b - (x+y) by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ α-β by omega) (show 0 ≤ X a b - x by omega)
  refine ⟨by omega, ?_⟩
  rw [← ex]
  constructor
  · intro e
    constructor
    · by_cases hsum : x+y = C a b
      · exact hsum
      · have := Int.mul_pos hβ (show 0 < C a b - (x+y) by omega)
        omega
    · by_cases hcoord : x = X a b
      · exact hcoord
      · have := Int.mul_pos (show 0 < α-β by omega) (show 0 < X a b - x by omega)
        omega
  · rintro ⟨e₁, e₂⟩
    rw [← e₁, ← e₂]
    grind

end Blocks

open Blocks in
theorem weighted_left (w : List Bool) (α β : Int) (hβ : 0 < β) (hα : β < α) :
    α * (run w).1 + β * (run w).2 ≤
      β * C (w.count false) (w.count true) + (α-β) * X (w.count false) (w.count true) ∧
    (α * (run w).1 + β * (run w).2 =
      β * C (w.count false) (w.count true) + (α-β) * X (w.count false) (w.count true) ↔
      w = List.replicate (w.count false) false ++ List.replicate (w.count true) true) :=
  weighted (track_all w) α β hβ hα

open Blocks in
theorem weighted_right (w : List Bool) (α β : Int) (hα : 0 < α) (hβ : α < β) :
    α * (run w).1 + β * (run w).2 ≤
      α * C (w.count false) (w.count true) + (β-α) * X (w.count true) (w.count false) ∧
    (α * (run w).1 + β * (run w).2 =
      α * C (w.count false) (w.count true) + (β-α) * X (w.count true) (w.count false) ↔
      w = List.replicate (w.count true) true ++ List.replicate (w.count false) false) := by
  rw [Int.add_comm (α * (run w).1) (β * (run w).2), symmC (w.count false) (w.count true)]
  exact weighted (flipTrack (track_all w)) β α hα hβ

end Signs
end

section -- Gaps

namespace Signs

def pad (k : Nat) (w : List Bool) := List.replicate k false ++ w

def spine : List Nat → Nat → List Bool
  | [], t => true :: pad t []
  | k :: g, t => true :: pad k (spine g t)

def word (l : Nat) (g : List Nat) (t : Nat) := pad l (spine g t)

@[simp] theorem pad_zero (w) : pad 0 w = w := rfl
@[simp] theorem pad_succ (k w) : pad (k+1) w = false :: pad k w := by
  simp [pad, List.replicate_succ]

@[simp] theorem pad_plus (k w) : (pad k w).count true = w.count true := by
  induction k <;> simp_all

@[simp] theorem pad_minus (k w) : (pad k w).count false = k + w.count false := by
  induction k <;> simp_all <;> omega

@[simp] theorem word_plus (l g t) : (word l g t).count true = g.length + 1 := by
  simp only [word, pad_plus]
  induction g <;> simp_all [spine]

@[simp] theorem word_minus (l g t) : (word l g t).count false = l + (g.sum + t) := by
  simp only [word, pad_minus]
  congr 1
  induction g <;> simp_all [spine, Nat.add_assoc]

theorem decomp (w : List Bool) :
    (∃ k, w = pad k []) ∨ ∃ l g t, w = word l g t := by
  induction w with
  | nil => exact .inl ⟨0, rfl⟩
  | cons s w ih =>
    rcases ih with ⟨k, rfl⟩ | ⟨l,g,t,rfl⟩ <;> cases s
    · exact .inl ⟨k+1, by simp⟩
    · exact .inr ⟨0, [], k, rfl⟩
    · exact .inr ⟨l+1,g,t,by simp [word]⟩
    · exact .inr ⟨0,l::g,t,rfl⟩

abbrev V := Int × Int

def coord (w : List Bool) : V := ((pair w).1, (pair w).2 - (pair w).1)
def rot (k : Nat) (v : V) : V :=
  if k % 3 = 0 then v else if k % 3 = 1 then (v.1+v.2, -v.1) else (v.2, -v.1-v.2)
def addStep (v : V) : V := (v.1+v.2, v.1)
def flipV (v : V) : V := (-v.1, -v.2)
def sameV (v u : V) : Prop := v = u ∨ v = flipV u

theorem coord_plus (w) : coord (true :: w) = addStep (coord w) := by
  simp [coord, pair, addStep]
  <;> omega

theorem coord_three (k w) : coord (pad (k+3) w) = flipV (coord (pad k w)) := by
  simp [pad_succ, coord, pair, flipV]
  <;> omega

theorem rotate (k w) : sameV (coord (pad k w)) (rot k (coord w)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 3
    · left
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [rot, coord, pair] <;> omega
    · obtain ⟨m, rfl⟩ : ∃ m, k = m+3 := ⟨k-3, by omega⟩
      rw [coord_three, show rot (m+3) = rot m by funext; simp [rot]]
      rcases ih m (by omega) with e | e
      · exact .inr (by rw [e])
      · left; rw [e]; simp [flipV]

theorem pad_same (k w v) (h : sameV (coord w) v) :
    sameV (coord (pad k w)) (rot k v) := by
  have hf : rot k (flipV v) = flipV (rot k v) := by
    unfold rot
    split <;> try split
    all_goals simp [flipV] <;> omega
  rcases h with e | e
  · rw [← e]; exact rotate k w
  · have r := rotate k w
    rw [e, hf] at r
    rcases r with a | a
    · exact .inr a
    · left; rw [a]; simp [flipV]

theorem plus_same (w v) (h : sameV (coord w) v) :
    sameV (coord (true :: w)) (addStep v) := by
  rw [coord_plus]
  rcases h with e | e
  · exact .inl (by rw [e])
  · right; rw [e]; simp [addStep, flipV] <;> omega

def core : List Nat → Nat → V
  | [], t => addStep (rot t (1,0))
  | k :: g, t => addStep (rot k (core g t))

theorem core_same (g t) : sameV (coord (spine g t)) (core g t) := by
  induction g with
  | nil => exact plus_same _ _ (pad_same t [] (1,0) (.inl rfl))
  | cons k g ih => exact plus_same _ _ (pad_same k _ _ ih)

def mag (w : List Bool) : Int := max (pair w).2 (-(pair w).2)
def readV (v : V) := max (v.1+v.2) (-(v.1+v.2))

theorem read_same (w v) (h : sameV (coord w) v) : mag w = readV v := by
  rcases h with h | h
  · rw [← h]; simp [readV, coord, mag]; omega
  · have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    simp only [coord,flipV] at a b
    unfold mag readV
    omega

theorem read_word (l g t) : mag (word l g t) = readV (rot l (core g t)) :=
  read_same _ _ (pad_same _ _ _ (core_same _ _))

theorem read_pad (k) : mag (pad k []) = readV (rot k (1,0)) :=
  read_same _ _ (rotate k [])


/-- After the first plus, the coordinate pair is controlled both in the
supremum norm and in the sum of absolute values. -/
def boxV (n : Nat) (v : V) : Prop :=
  -f (n+1) ≤ v.1 ∧ v.1 ≤ f (n+1) ∧ -f (n+1) ≤ v.2 ∧ v.2 ≤ f (n+1) ∧
  -f (n+2) ≤ v.1+v.2 ∧ v.1+v.2 ≤ f (n+2) ∧
  -f (n+2) ≤ v.1-v.2 ∧ v.1-v.2 ≤ f (n+2)

private theorem box_step (n k v) (h : boxV n v) :
    boxV (n+1) (addStep (rot k v)) := by
  have hf : f (n+1+2) = f (n+1) + f (n+2) := by rw [f]
  have hm : f (n+1) ≤ f (n+2) := by rw [show f (n+2) = f n + f (n+1) by rw [f]]; have := f_nonneg n; omega
  unfold boxV at *
  rw [show n+1+1 = n+2 by rfl]
  unfold rot
  split
  · simp only [addStep]; omega
  · split <;> simp only [addStep] <;> omega

theorem core_box (g t) : boxV (g.length + 1) (core g t) := by
  induction g with
  | nil => exact box_step 0 t (1,0) (by unfold boxV; decide)
  | cons k g ih => exact box_step _ _ _ ih

def good (g : List Nat) (t : Nat) := t % 3 = 0 ∧ ∀ k ∈ g, k % 3 ≠ 2
def bits (g : List Nat) : List Bool := g.map (fun k => decide (k % 3 = 1))

theorem core_loss (g t) (h : ¬good g t) : boxV g.length (core g t) := by
  induction g with
  | nil =>
    have h0 : t % 3 ≠ 0 := by simpa [good] using h
    simp only [core,rot, ite_eq_right h0]
    split <;> unfold boxV <;> decide
  | cons k g ih =>
    by_cases hk : k % 3 = 2
    · have hb := core_box g t
      simp only [List.length_cons, core, rot, ite_eq_right (show k % 3 ≠ 0 by omega),
        ite_eq_right (show k % 3 ≠ 1 by omega), addStep, boxV] at hb ⊢
      omega
    · exact box_step _ _ _ (ih (fun hg => h ⟨hg.1, by simpa [hk] using hg.2⟩))

theorem core_run (g t) (h : good g t) : core g t = run (bits g) := by
  induction g with
  | nil => simp [core, rot, h.1, addStep, bits, run]
  | cons k g ih =>
    have hk := h.2 k (by simp)
    have ih' := ih ⟨h.1, fun a ha => h.2 a (by simp [ha])⟩
    have : k % 3 = 0 ∨ k % 3 = 1 := by omega
    rcases this with e | e <;> simp [core, ih', rot, e, addStep, bits, run] <;> omega

theorem run_positive (w) : 0 < (run w).1 ∧ 0 < (run w).2 := by
  induction w with
  | nil => decide
  | cons a w ih => cases a <;> simp only [run] <;> omega

def clean (l : Nat) (g : List Nat) (t : Nat) := l % 3 = 0 ∧ good g t

theorem clean_value (l g t) (h : clean l g t) :
    mag (word l g t) = val (bits g) := by
  rw [read_word, core_run g t h.2]
  simp only [rot, h.1, ite_true, readV, val]
  have := run_positive (bits g)
  omega

theorem bad_bound (l g t) (h : ¬clean l g t) :
    mag (word l g t) ≤ f (g.length+2) := by
  rw [read_word]
  by_cases hl : l % 3 = 0
  · have hb := core_loss g t (fun hg => h ⟨hl,hg⟩)
    unfold boxV at hb
    simp only [rot, hl, ite_true, readV]
    omega
  · have hb := core_box g t
    unfold boxV at hb
    rw [show g.length+1+1 = g.length+2 by rfl] at hb
    simp only [rot, ite_eq_right hl]
    split <;> simp only [readV] <;> omega

theorem bits_size (g) : (bits g).length = g.length := by simp [bits]

theorem bits_count (g : List Nat) (h : ∀ k ∈ g, k % 3 ≠ 2) :
    (bits g).count true ≤ g.sum ∧ (bits g).count true % 3 = g.sum % 3 := by
  induction g with
  | nil => simp [bits]
  | cons k g ih =>
    have hk := h k (by simp)
    have he := ih (fun a ha => h a (by simp [ha]))
    have : k % 3 = 0 ∨ k % 3 = 1 := by omega
    unfold bits at *
    rcases this with e | e <;> simp [e] <;> omega

theorem complement_count (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => decide
  | cons a w ih => cases a <;> simp <;> omega

end Signs
end

section -- Quota

namespace Signs

/-- A reduced internal gap word of length n may carry j single minuses.
The remaining r-j minuses are distributed in triples. -/
def ok (n r j : Nat) : Prop := j ≤ n ∧ j ≤ r ∧ j % 3 = r % 3

instance (n r j : Nat) : Decidable (ok n r j) := by
  unfold ok
  infer_instance

/-- The order matters. The final alternative is sufficient for n at least two. -/
def pick (n r : Nat) : Nat :=
  if ok n r 0 then 0
  else if ok n r n then n
  else if ok n r 2 then 2
  else if ok n r (n-2) then n-2
  else if ok n r 4 then 4
  else 1

def cost (n j : Nat) : Int := f j * f (n-j)

theorem pick_ok (n r : Nat) (hn : 2 ≤ n) : ok n r (pick n r) := by
  unfold pick
  repeat' first | split | assumption | (unfold ok at *; omega)

private theorem quotaStep (a : Nat) : f (a+2) = f a + f (a+1) := by rw [f]

private theorem quotaAdd (a : Nat) : ∀ b : Nat,
    f (a+b+1) = f a * f b + f (a+1) * f (b+1)
  | 0 => by simp [f]
  | 1 => by simp [f]
  | b+2 => by
    rw [show a+(b+2)+1 = (a+b+1)+2 by omega, f, quotaAdd a b,
        show a+b+1+1 = a+(b+1)+1 by omega, quotaAdd a (b+1)]
    rw [quotaStep (b+1), quotaStep b]
    grind

theorem cost_small (n j : Nat) (hj : j ≤ n) : cost n j < f (n+1) := by
  have h := quotaAdd j (n-j)
  rw [Nat.add_sub_of_le hj] at h
  rw [h, cost]
  have := Int.mul_pos (f_pos j) (f_pos (n-j))
  omega

private theorem sameCost {n j t : Nat}
    (he : j = t ∨ j = n - t) (ht : t ≤ n) : cost n t = cost n j := by
  rcases he with rfl | rfl
  · rfl
  · unfold cost
    rw [Nat.sub_sub_self ht, Int.mul_comm]

private theorem costPos {n j : Nat} (h : 0 < j) (k : j < n) : 0 < cost n j := by
  have pos (i : Nat) (hi : 0 < i) : 0 < f i := by
    cases i with
    | zero => omega
    | succ i => exact f_pos i
  exact Int.mul_pos (pos j h) (pos (n-j) (by omega))

/- Comparing with an even index t ∈ {2,4}, away from either endpoint,
the cost difference factors as F(j-t) F(n-j-t). -/
private theorem middleTwo (a b : Nat) :
    f 2 * f (a+b+4) + f (a+1) * f (b+1) = f (a+3) * f (b+3) := by
  rw [show a+b+4 = a+(b+3)+1 by omega, quotaAdd, show f 2 = 1 by decide]
  rw [quotaStep (a+1), quotaStep a, quotaStep (b+2), quotaStep (b+1), quotaStep b]
  grind

private theorem middleFour (a b : Nat) :
    f 4 * f (a+b+6) + f (a+1) * f (b+1) = f (a+5) * f (b+5) := by
  rw [show a+b+6 = a+(b+5)+1 by omega, quotaAdd, show f 4 = 3 by decide]
  rw [quotaStep (a+3), quotaStep (a+2), quotaStep (a+1), quotaStep a,
      quotaStep (b+4), quotaStep (b+3), quotaStep (b+2), quotaStep (b+1), quotaStep b]
  grind

theorem betterTwo (n j : Nat) (ha : 0 < j) (hb : j < n)
    (hc : j ≠ 2) (hd : j ≠ n-2) (hn : 3 ≤ n) :
    cost n 2 < cost n j := by
  by_cases h : j = 1 ∨ j = n-1
  · rw [← sameCost h (by omega)]
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 4 := ⟨n-4, by omega⟩
    change f 2 * f (a+2) < f 1 * f (a+3)
    rw [show f 2 = 1 by decide, show f 1 = 1 by decide, quotaStep (a+1)]
    have := f_pos a
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · obtain ⟨a, ha'⟩ : ∃ a, j = a + 3 := ⟨j-3, by omega⟩
    obtain ⟨b, hb'⟩ : ∃ b, n-j = b + 3 := ⟨n-j-3, by omega⟩
    unfold cost
    rw [show n-2 = a+b+4 by omega, hb', ha', ← middleTwo]
    have := Int.mul_pos (f_pos a) (f_pos b)
    omega

private theorem betterFour (n j : Nat) (ha : 0 < j) (hb : j < n)
    (hc : j ≠ 2) (hd : j ≠ n-2) (he : j ≠ 4) (hf : j ≠ n-4)
    (hn : 5 ≤ n) :
    cost n 4 < cost n j := by
  by_cases h : j = 1 ∨ j = n-1
  · rw [← sameCost h (by omega)]
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 6 := ⟨n-6, by omega⟩
    change f 4 * f (a+2) < f 1 * f (a+5)
    rw [show f 4 = 3 by decide, show f 1 = 1 by decide,
        quotaStep (a+3), quotaStep (a+2), quotaStep (a+1)]
    have := f_pos a
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  by_cases k : j = 3 ∨ j = n-3
  · rw [← sameCost k (by omega)]
    by_cases hn6 : n = 6
    · subst n
      decide
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 8 := ⟨n-8, by omega⟩
    change f 4 * f (a+4) < f 3 * f (a+5)
    rw [show f 4 = 3 by decide, show f 3 = 2 by decide,
        quotaStep (a+3), quotaStep (a+2), quotaStep (a+1)]
    have := f_pos a
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · obtain ⟨a, ha'⟩ : ∃ a, j = a + 5 := ⟨j-5, by omega⟩
    obtain ⟨b, hb'⟩ : ∃ b, n-j = b + 5 := ⟨n-j-5, by omega⟩
    unfold cost
    rw [show n-4 = a+b+6 by omega, hb', ha', ← middleFour]
    have := Int.mul_pos (f_pos a) (f_pos b)
    omega

private theorem pickStrict (n r j : Nat) (hn : 2 ≤ n) (hj : ok n r j)
    (a : j ≠ pick n r) (b : j ≠ n - pick n r) :
    cost n (pick n r) < cost n j := by
  generalize hp : pick n r = t at *
  unfold pick at hp
  unfold ok at hp hj
  split at hp
  · subst t
    rw [cost, show f 0 = 0 by decide, Int.zero_mul]
    exact costPos (by omega) (by omega)
  split at hp
  · subst t
    rw [cost, Nat.sub_self, show f 0 = 0 by decide, Int.mul_zero]
    exact costPos (by omega) (by omega)
  split at hp
  · subst t
    apply betterTwo <;> omega
  split at hp
  · subst t
    rw [← sameCost (n := n) (j := n-2) (t := 2) (.inr rfl) hn]
    apply betterTwo <;> omega
  split at hp
  · subst t
    apply betterFour <;> omega
  · omega

theorem pick_min (n r j : Nat) (hn : 2 ≤ n) (hj : ok n r j) :
    cost n (pick n r) ≤ cost n j := by
  by_cases he : j = pick n r ∨ j = n - pick n r
  · exact Int.le_of_eq (sameCost he (pick_ok n r hn).1)
  · exact Int.le_of_lt (pickStrict n r j hn hj (by omega) (by omega))

theorem pick_eq (n r j : Nat) (hn : 2 ≤ n) (hj : ok n r j) :
    cost n (pick n r) = cost n j ↔ j = pick n r ∨ j = n - pick n r := by
  constructor
  · intro h
    by_cases he : j = pick n r ∨ j = n - pick n r
    · exact he
    · have := pickStrict n r j hn hj (by omega) (by omega)
      omega
  · exact fun he => sameCost he (pick_ok n r hn).1

end Signs
end

section -- Extremal

namespace Signs

def top (n r : Nat) : Int := f (n+3) - cost n (pick n r)
def peak : Nat → Nat → Int
  | 0, r => if r%3 = 1 then 0 else 1
  | 1, r => if r%3 = 0 then 2 else 1
  | 2, r => if r%3 = 2 then 2 else 3
  | n+3, r => top (n+2) r

def oneCase (i k : Nat) : Prop := (i+k)%3 ≠ 0 ∨ (i = 0 ∧ k = 0)
def twoCase (i j k : Nat) : Prop :=
  (i = 0 ∧ j ≤ 1 ∧ k = 0) ∨ (i,j,k) = (0,0,2) ∨ (i,j,k) = (0,1,1) ∨
  (i,j,k) = (1,1,0) ∨ (i,j,k) = (2,0,0)

def pattern (l : Nat) (g : List Nat) (t : Nat) : Prop :=
  let j := (bits g).count true
  let u := pick g.length (l + (g.sum + t))
  clean l g t ∧ Sorted (bits g) ∧ (j = u ∨ j = g.length - u)

def wins (l : Nat) (g : List Nat) (t : Nat) : Prop :=
  match g with
  | [] => oneCase (l%3) (t%3)
  | [k] => twoCase (l%3) (k%3) (t%3)
  | _ => pattern l g t

theorem no_plus (r) : mag (pad r []) = peak 0 r := by
  rw [read_pad]
  simp only [peak, rot]
  split <;> split <;> first | rfl | omega | (simp [readV]; omega)

private theorem one_table :
    ∀ i k : Fin 3,
    let y := readV (rot i.val (core [] k.val))
    let m := peak 1 (i.val + k.val)
    y ≤ m ∧ (y = m ↔ oneCase i.val k.val) := by
  unfold oneCase
  decide

private theorem two_table :
    ∀ i j k : Fin 3,
    let y := readV (rot i.val (core [j.val] k.val))
    let m := peak 2 (i.val + (j.val + k.val))
    y ≤ m ∧ (y = m ↔ twoCase i.val j.val k.val) := by
  unfold twoCase
  decide

theorem one_plus (l t : Nat) :
    mag (word l [] t) ≤ peak 1 (l+t) ∧
    (mag (word l [] t) = peak 1 (l+t) ↔ oneCase (l%3) (t%3)) := by
  rw [read_word]
  have e := one_table ⟨l%3,by omega⟩ ⟨t%3,by omega⟩
  have he : (l%3+t%3)%3 = (l+t)%3 := by omega
  simpa only [core, rot, Nat.mod_mod, peak, he] using e

theorem two_plus (l k t : Nat) :
    mag (word l [k] t) ≤ peak 2 (l+(k+t)) ∧
    (mag (word l [k] t) = peak 2 (l+(k+t)) ↔ twoCase (l%3) (k%3) (t%3)) := by
  rw [read_word]
  have e := two_table ⟨l%3,by omega⟩ ⟨k%3,by omega⟩ ⟨t%3,by omega⟩
  have he : (l%3+(k%3+t%3))%3 = (l+(k+t))%3 := by omega
  simpa only [core, rot, Nat.mod_mod, peak, he] using e


theorem strict_margin (n r : Nat) (hn : 2 ≤ n) : f (n+2) < top n r := by
  have h := cost_small n _ (pick_ok n r hn).1
  unfold top
  rw [show f (n+3) = f (n+1) + f (n+2) by rw [f]]
  omega

theorem large (l g t) (hn : 2 ≤ g.length) :
    mag (word l g t) ≤ top g.length (l+(g.sum+t)) ∧
    (mag (word l g t) = top g.length (l+(g.sum+t)) ↔ pattern l g t) := by
  by_cases hc : clean l g t
  · have a := bits_count g hc.2.2
    have b := complement_count (bits g)
    rw [bits_size] at b
    have hl := hc.1
    have ht := hc.2.1
    have hj : ok g.length (l+(g.sum+t)) ((bits g).count true) := by unfold ok; omega
    have hu := pick_min _ _ _ hn hj
    have he := pick_eq _ _ _ hn hj
    have hb := block_bound (bits g)
    have hs := block_eq (bits g)
    rw [bits_size, show (bits g).count false = g.length - (bits g).count true by omega] at hb hs
    rw [clean_value _ _ _ hc]
    unfold pattern top
    dsimp only
    rw [← he, ← hs]
    unfold cost at *
    exact ⟨by omega, fun e => ⟨hc, by omega, by omega⟩, fun e => by omega⟩
  · have ha := bad_bound _ _ _ hc
    have hb := strict_margin _ (l+(g.sum+t)) hn
    exact ⟨by omega, fun _ => by omega, fun e => False.elim (hc e.1)⟩

theorem all_gaps (l g t) :
    mag (word l g t) ≤ peak (g.length+1) (l+(g.sum+t)) ∧
    (mag (word l g t) = peak (g.length+1) (l+(g.sum+t)) ↔ wins l g t) := by
  match g with
  | [] => simpa [wins] using one_plus l t
  | [k] => simpa [wins] using two_plus l k t
  | a::b::g => exact large l (a::b::g) t (by simp)

def champion (w : List Bool) : Prop :=
  (∃ r, w = pad r []) ∨ ∃ l g t, w = word l g t ∧ wins l g t

theorem classification (w : List Bool) :
    mag w ≤ peak (w.count true) (w.count false) ∧
    (mag w = peak (w.count true) (w.count false) ↔ champion w) := by
  have h : mag w ≤ peak (w.count true) (w.count false) ∧
      (mag w = peak (w.count true) (w.count false) → champion w) := by
    rcases decomp w with ⟨r,rfl⟩ | ⟨l,g,t,rfl⟩
    · simp only [pad_plus, pad_minus, List.count_nil, Nat.add_zero, no_plus]
      exact ⟨Int.le_refl _, fun _ => .inl ⟨r, rfl⟩⟩
    · rw [word_plus, word_minus]
      have e := all_gaps l g t
      exact ⟨e.1, fun he => .inr ⟨l,g,t,rfl,e.2.mp he⟩⟩
  refine ⟨h.1,h.2,?_⟩
  rintro (⟨r,rfl⟩ | ⟨l,g,t,rfl,hw⟩)
  · simp [no_plus]
  · rw [word_plus, word_minus]
    exact (all_gaps l g t).2.mpr hw

def skeleton (a b : Nat) : List Nat := List.replicate a 0 ++ List.replicate b 1

private theorem skeleton_info (a b : Nat) :
    (skeleton a b).length = a+b ∧ (skeleton a b).sum = b ∧
    good (skeleton a b) 0 ∧ (bits (skeleton a b)).count true = b ∧
    Sorted (bits (skeleton a b)) := by
  have hg : good (skeleton a b) 0 := by
    refine ⟨rfl, ?_⟩
    intro k hk
    simp [skeleton] at hk
    rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  refine ⟨by simp [skeleton], ?_, hg, ?_, .inl ?_⟩
  · have hz : (List.replicate a 0 : List Nat).sum = 0 := by
      induction a <;> simp_all [List.replicate_succ]
    have ho : (List.replicate b 1 : List Nat).sum = b := by
      clear hg
      induction b <;> simp_all [List.replicate_succ, Nat.add_comm]
    simp [skeleton, hz, ho]
  · simp [skeleton, bits, List.count_replicate]
  · simp [skeleton, bits, List.count_replicate]

theorem witness_large (n r : Nat) (hn : 2 ≤ n) :
    let u := pick n r
    let w := word (r-u) (skeleton (n-u) u) 0
    w.count true = n+1 ∧ w.count false = r ∧ mag w = top n r := by
  let u := pick n r
  have hu : ok n r u := pick_ok n r hn
  unfold ok at hu
  have hh := skeleton_info (n-u) u
  have hl : (skeleton (n-u) u).length = n := by omega
  have hr : r-u+((skeleton (n-u) u).sum+0) = r := by omega
  have hp : pattern (r-u) (skeleton (n-u) u) 0 := by
    refine ⟨⟨by omega,hh.2.2.1⟩, hh.2.2.2.2, .inl ?_⟩
    rw [hl, hr]; exact hh.2.2.2.1
  have e := (large (r-u) (skeleton (n-u) u) 0 (by omega)).2.mpr hp
  rw [hl, hr] at e
  exact ⟨(word_plus _ _ _).trans (by rw [hl]), (word_minus _ _ _).trans hr, e⟩

theorem attainable (q r : Nat) :
    ∃ w : List Bool, w.count true = q ∧ w.count false = r ∧ mag w = peak q r := by
  match q with
  | 0 => exact ⟨pad r [],by simp,by simp,no_plus r⟩
  | 1 =>
    refine ⟨word r [] 0,by simp,by simp,?_⟩
    simpa using (one_plus r 0).2.mpr (by unfold oneCase; omega)
  | 2 =>
    let k := if r % 3 = 1 then 1 else 0
    have ha : k ≤ r := by unfold k; split <;> omega
    refine ⟨word (r-k) [k] 0,by simp,by simp; omega,?_⟩
    have hc : twoCase ((r-k)%3) (k%3) (0%3) := by
      unfold k
      split <;> simp [twoCase] <;> omega
    have e := (two_plus (r-k) k 0).2.mpr hc
    rw [show r-k+(k+0) = r by omega] at e
    exact e
  | n+3 => exact ⟨_, witness_large (n+2) r (by omega)⟩

def absDet (w : List Bool) : Int :=
  let d := det (w.length + 1) (tri w)
  max d (-d)

theorem absDet_eq (w) : absDet w = mag w := by
  simp [absDet, determinant_eq, mag]

theorem main_result (q r : Nat) :
    (∃ w : List Bool, w.count true = q ∧ w.count false = r ∧ absDet w = peak q r) ∧
    (∀ w : List Bool, w.count true = q → w.count false = r →
      absDet w ≤ peak q r ∧ (absDet w = peak q r ↔ champion w)) := by
  simp only [absDet_eq]
  exact ⟨attainable q r, by rintro w rfl rfl; exact classification w⟩

theorem path_result (q r : Nat) :
    (∃ w : List Bool, w.count true = q ∧ w.count false = r ∧
      max (pathSum w) (-(pathSum w)) = peak q r) ∧
    (∀ w : List Bool, w.count true = q → w.count false = r →
      max (pathSum w) (-(pathSum w)) ≤ peak q r ∧
      (max (pathSum w) (-(pathSum w)) = peak q r ↔ champion w)) := by
  simpa only [absDet, determinant_path] using main_result q r

end Signs

namespace Signs

theorem fibonacci_ceiling (q r : Nat) (hq : 1 ≤ q) :
    peak q r ≤ f (q+2) ∧
    (peak q r = f (q+2) ↔ r%3 = 0 ∨ (q-1 ≤ r ∧ r%3 = (q-1)%3)) := by
  match q with
  | 0 => omega
  | 1 => simp [peak, f]; split <;> omega
  | 2 => simp [peak, f]; split <;> omega
  | n+3 =>
    change top (n+2) r ≤ f (n+2+3) ∧
        (top (n+2) r = f (n+2+3) ↔ r%3 = 0 ∨ (n+2 ≤ r ∧ r%3 = (n+2)%3))
    have okp := pick_ok (n+2) r (by omega)
    have hlo := Int.mul_nonneg (f_nonneg (pick (n+2) r)) (f_nonneg (n+2-pick (n+2) r))
    unfold top cost
    refine ⟨by omega, ?_⟩
    by_cases h : r%3 = 0
    · have he : pick (n+2) r = 0 := by simp [pick,ok,h]
      rw [he]; simp [f,h]
    by_cases k : n+2 ≤ r ∧ r%3 = (n+2)%3
    · have he : pick (n+2) r = n+2 := by
        have he : ¬ok (n+2) r 0 := by unfold ok; omega
        have hi : ok (n+2) r (n+2) := by unfold ok; omega
        simp [pick,he,hi]
      rw [he]; simp [f,k]
    · have pos (i : Nat) (hi : 0 < i) : 0 < f i := by
        cases i with
        | zero => omega
        | succ i => exact f_pos i
      unfold ok at okp
      have he := Int.mul_pos (pos (pick (n+2) r) (by omega)) (pos (n+2-pick (n+2) r) (by omega))
      omega

theorem quota_example :
    pick 11 7 = 4 ∧ peak 12 7 = 338 ∧
    ∀ j : Nat, ok 11 7 j → (cost 11 (pick 11 7) = cost 11 j ↔ j = 4 ∨ j = 7) := by
  refine ⟨by decide,by decide,?_⟩
  intro j hj
  exact pick_eq 11 7 j (by decide) hj

end Signs
end

section -- Lifts

namespace Signs

/-- Binomial coefficients by Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

namespace Lifts

private theorem above (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih k (by omega), ih (k+1) (by omega)]

private theorem diagonal (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, ih, above n (n+1) (by omega)]

/-- Separate the first gap from all later gaps. -/
abbrev Gaps := Nat × List Nat

def encode (a : Nat) : List Nat → List Bool
  | [] => pad a []
  | b::g => pad a (true :: encode b g)

def decode : List Bool → Gaps
  | [] => (0, [])
  | false :: w => ((decode w).1 + 1, (decode w).2)
  | true :: w => (0, (decode w).1 :: (decode w).2)

private theorem decode_pad (k w) :
    decode (pad k w) = ((decode w).1+k, (decode w).2) := by
  induction k <;> simp_all [decode, Nat.add_assoc]

theorem left_inverse (a g) : decode (encode a g) = (a,g) := by
  induction g generalizing a with
  | nil => simp [encode, decode_pad, decode]
  | cons b g ih => simp [encode, decode_pad, decode, ih]

theorem encode_word (l g t) : encode l (g ++ [t]) = word l g t := by
  induction g generalizing l with
  | nil => rfl
  | cons b g ih =>
    simp only [List.cons_append, encode, ih]
    rfl

def consGap (a : Nat) (v : Gaps) : Gaps := (a, v.1 :: v.2)
def triple (v : Gaps) : Gaps := (v.1+3, v.2)

/-- Split according to whether the first gap receives any triples. -/
def fill : Nat → List Nat → Nat → List Gaps
  | a, [], m => [(a+3*m, [])]
  | a, b::g, 0 => (fill b g 0).map (consGap a)
  | a, b::g, m+1 => (fill b g (m+1)).map (consGap a) ++ (fill a (b::g) m).map triple
termination_by _ g m => g.length + m
decreasing_by all_goals simp <;> omega

theorem size (a g m) : (fill a g m).length = choose (m+g.length) g.length := by
  induction g generalizing a m with
  | nil => simp [fill, choose]
  | cons b g ih =>
    induction m with
    | zero => simp [fill, ih, diagonal]
    | succ m hm =>
      rw [fill, List.length_append, List.length_map, List.length_map, ih, hm]
      simp only [List.length_cons, Nat.succ_add, Nat.add_succ, choose]

private theorem sum_mod (h : List Nat) : (h.map (· % 3)).sum ≤ h.sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons k h ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem mem_cons_map (k w a) (s : List Gaps) :
    (k,w) ∈ s.map (consGap a) ↔ k = a ∧ ∃ j h, w = j::h ∧ (j,h) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨j,u⟩, hj, e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨rfl,j,u,rfl,hj⟩
  · rintro ⟨rfl, j, u, rfl, hj⟩
    exact List.mem_map.mpr ⟨(j,u), hj, rfl⟩

private theorem mem_triple_map (k w) (s : List Gaps) :
    (k,w) ∈ s.map triple ↔ ∃ j, k = j+3 ∧ (j,w) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨j,u⟩, hj, e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨j,rfl,hj⟩
  · rintro ⟨j,rfl,hj⟩
    exact List.mem_map.mpr ⟨(j,w), hj, rfl⟩

theorem mem_fill (a g m k w) (ha : a < 3) (hg : ∀ b ∈ g, b < 3) :
    (k,w) ∈ fill a g m ↔
    k % 3 = a ∧ w.map (· % 3) = g ∧ k + w.sum = a + g.sum + 3*m := by
  induction g generalizing a m k w with
  | nil =>
    simp only [fill, List.mem_singleton, Prod.mk.injEq, List.map_eq_nil_iff, List.sum_nil]
    constructor
    · rintro ⟨rfl, rfl⟩
      simp [Nat.mod_eq_of_lt ha]
    · rintro ⟨hk, rfl, hs⟩
      exact ⟨by simpa using hs, rfl⟩
  | cons b g ih =>
    obtain ⟨hb, hrest⟩ : b < 3 ∧ ∀ c ∈ g, c < 3 := by simpa using hg
    have first (n k w) : (k,w) ∈ (fill b g n).map (consGap a) ↔
        k = a ∧ w.map (· % 3) = b::g ∧ k+w.sum = a+(b::g).sum + 3*n := by
      rw [mem_cons_map]
      cases w with
      | nil => simp
      | cons j u =>
        simp only [List.cons.injEq, List.map_cons, List.sum_cons]
        constructor
        · rintro ⟨rfl, z, v, ⟨rfl,rfl⟩, hv⟩
          obtain ⟨hj, hu, hs⟩ := (ih b n j u hb hrest).mp hv
          exact ⟨rfl, ⟨hj, hu⟩, by omega⟩
        · rintro ⟨rfl, ⟨hj,hu⟩, hs⟩
          exact ⟨rfl,j,u,⟨rfl,rfl⟩, (ih b n j u hb hrest).mpr ⟨hj,hu,by omega⟩⟩
    induction m generalizing k w with
    | zero =>
      rw [fill, first]
      constructor
      · rintro ⟨rfl, hw, hs⟩
        exact ⟨Nat.mod_eq_of_lt ha, hw, hs⟩
      · rintro ⟨hk, hw, hs⟩
        have hle := sum_mod w
        rw [hw] at hle
        exact ⟨by omega, hw, hs⟩
    | succ m hm =>
      rw [fill, List.mem_append, first, mem_triple_map]
      constructor
      · rintro (⟨rfl, hw, hs⟩ | ⟨j, rfl, hj⟩)
        · exact ⟨Nat.mod_eq_of_lt ha, hw, hs⟩
        · obtain ⟨hk,hw,hs⟩ := (hm j w).mp hj
          exact ⟨by omega, hw, by omega⟩
      · rintro ⟨hk, hw, hs⟩
        by_cases h : k = a
        · exact .inl ⟨h, hw, hs⟩
        · exact .inr ⟨k-3, by omega, (hm (k-3) w).mpr ⟨by omega, hw, by omega⟩⟩

private theorem nodup_map {α β : Type} (f : α → β) (hf : Function.Injective f)
    {s : List α} (h : s.Nodup) : (s.map f).Nodup := by
  induction s with
  | nil => simp
  | cons v s ih =>
    obtain ⟨hv, hs⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, ih hs⟩
    intro hm
    obtain ⟨u, hu, e⟩ := List.mem_map.mp hm
    exact hv (hf e ▸ hu)

private theorem cons_inj (a : Nat) : Function.Injective (consGap a) := by
  rintro ⟨j,g⟩ ⟨k,h⟩
  simp [consGap]

private theorem triple_inj : Function.Injective triple := by
  rintro ⟨j,g⟩ ⟨k,h⟩
  simp [triple]

private theorem lower (a g m) (v : Gaps) (hv : v ∈ fill a g m) : a ≤ v.1 := by
  induction g generalizing a m v with
  | nil =>
    rw [fill, List.mem_singleton] at hv
    subst v
    simp
  | cons b g _ =>
    induction m generalizing v with
    | zero =>
      rw [fill] at hv
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
      exact Nat.le_refl _
    | succ m ih =>
      rw [fill, List.mem_append] at hv
      rcases hv with hv | hv
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
        exact Nat.le_refl _
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact Nat.le_trans (ih u hu) (Nat.le_add_right u.1 3)

theorem no_repetition (a g m) : (fill a g m).Nodup := by
  induction g generalizing a m with
  | nil => simp [fill]
  | cons b g ih =>
    induction m with
    | zero => rw [fill]; exact nodup_map _ (cons_inj a) (ih b 0)
    | succ m hm =>
      rw [fill]
      refine List.nodup_append.mpr ⟨nodup_map _ (cons_inj a) (ih b (m+1)),
        nodup_map _ triple_inj hm, ?_⟩
      intro x hx y hy e
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      have hl := lower _ _ _ v hv
      have he : a = v.1 + 3 := congrArg Prod.fst e
      omega

private theorem split_last (s : List Nat) (h : s ≠ []) : ∃ u a, s = u ++ [a] := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases hs : s = []
    · exact ⟨[], a, by simp [hs]⟩
    obtain ⟨u,b,rfl⟩ := ih hs
    exact ⟨a::u,b,rfl⟩

end Lifts

open Lifts

theorem word_injective {l g t l' g' t'} (h : word l g t = word l' g' t') :
    l = l' ∧ g = g' ∧ t = t' := by
  rw [← encode_word, ← encode_word] at h
  have he := congrArg decode h
  rw [left_inverse, left_inverse] at he
  obtain ⟨hl, hg⟩ := Prod.mk.inj he
  obtain ⟨eg, et⟩ := List.append_inj' hg rfl
  exact ⟨hl, eg, (List.cons.inj et).1⟩

/-- All words obtained by adding m triples across the gaps, including both ends. -/
def lifts (l : Nat) (g : List Nat) (t m : Nat) : List (List Bool) :=
  (fill l (g ++ [t]) m).map (fun v => encode v.1 v.2)

theorem lifts_length (l g t m) :
    (lifts l g t m).length = choose (m + (g.length+1)) (g.length+1) := by
  simp [lifts, size]

theorem lifts_nodup (l g t m) : (lifts l g t m).Nodup := by
  apply nodup_map _ _ (no_repetition l (g ++ [t]) m)
  rintro ⟨a, u⟩ ⟨b, v⟩ he
  have hf := congrArg decode he
  simpa only [left_inverse] using hf

theorem mem_lifts (l g t m w) (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3) :
    w ∈ lifts l g t m ↔ ∃ l' g' t', w = word l' g' t' ∧ l' % 3 = l ∧
      g'.map (· % 3) = g ∧ t' % 3 = t ∧ w.count false = l + (g.sum + t) + 3*m := by
  have hh : ∀ b ∈ g ++ [t], b < 3 := by
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact hg b h
    · simpa [List.mem_singleton.mp h] using ht
  unfold lifts
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k, v⟩, hkv, rfl⟩
    obtain ⟨hk, hv, hs⟩ := (mem_fill l (g ++ [t]) m k v hl hh).mp hkv
    have hne : v ≠ [] := by intro e; simp [e] at hv
    obtain ⟨u, j, rfl⟩ := split_last v hne
    rw [List.map_append, List.map_singleton] at hv
    obtain ⟨hu, hj⟩ := List.append_inj' hv rfl
    refine ⟨k, u, j, encode_word k u j, hk, hu, (List.cons.inj hj).1, ?_⟩
    simpa [encode_word] using hs
  · rintro ⟨k,u,j,rfl,hk,hu,hj,hs⟩
    refine ⟨(k,u ++ [j]), ?_, encode_word k u j⟩
    apply (mem_fill l (g ++ [t]) m k (u ++ [j]) hl hh).mpr
    exact ⟨hk, by simp [hu,hj], by simpa using hs⟩

/-- Distinct reduced vectors or distinct triple counts give disjoint families. -/
theorem lifts_unique {l g t m l' g' t' m' w}
    (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3)
    (hl' : l' < 3) (hg' : ∀ b ∈ g', b < 3) (ht' : t' < 3)
    (hw : w ∈ lifts l g t m) (hw' : w ∈ lifts l' g' t' m') :
    l = l' ∧ g = g' ∧ t = t' ∧ m = m' := by
  obtain ⟨k,u,j,e,hk,hu,hj,hs⟩ := (mem_lifts _ _ _ _ _ hl hg ht).mp hw
  obtain ⟨k',u',j',e',hk',hu',hj',hs'⟩ := (mem_lifts _ _ _ _ _ hl' hg' ht').mp hw'
  obtain ⟨rfl,rfl,rfl⟩ := word_injective (e.symm.trans e')
  have el := hk.symm.trans hk'
  have eg := hu.symm.trans hu'
  have et := hj.symm.trans hj'
  rw [el,eg,et] at hs
  exact ⟨el,eg,et,by omega⟩

end Signs
end

section -- Fibres

namespace Signs

theorem reduce_gaps (l g t) :
    mag (word l g t) = mag (word (l%3) (g.map (· % 3)) (t%3)) := by
  have h : core g t = core (g.map (· % 3)) (t%3) := by
    induction g with
    | nil => simp only [List.map_nil,core,rot,Nat.mod_mod]
    | cons k g ih => simp only [List.map_cons,core,rot,ih,Nat.mod_mod]
  simp only [read_word,rot,h,Nat.mod_mod]

theorem fibre_value (l g t m w) (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3)
    (hw : w ∈ lifts l g t m) :
    w.count true = g.length + 1 ∧ w.count false = l + (g.sum + t) + 3*m ∧
    absDet w = absDet (word l g t) := by
  obtain ⟨x,y,z,rfl,hx,hy,hz,hr⟩ := (mem_lifts _ _ _ _ _ hl hg ht).mp hw
  refine ⟨?_,hr,?_⟩
  · rw [word_plus, ← hy, List.length_map]
  · rw [absDet_eq, absDet_eq, reduce_gaps x y z, hx,hy,hz]


theorem fibre_extremal (l g t m) (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3) :
    (∀ w ∈ lifts l g t m, champion w) ↔
    absDet (word l g t) = peak (g.length+1) (l+(g.sum+t)+3*m) := by
  have eq (w) (hw : w ∈ lifts l g t m) :
      champion w ↔ absDet (word l g t) = peak (g.length+1) (l+(g.sum+t)+3*m) := by
    obtain ⟨a,b,c⟩ := fibre_value l g t m w hl hg ht hw
    rw [← (classification w).2, ← absDet_eq, a, b, c]
  constructor
  · intro h
    have hw : word (l+3*m) g t ∈ lifts l g t m := by
      refine (mem_lifts _ _ _ _ _ hl hg ht).mpr ⟨_,_,_,rfl,by omega,?_,by omega,?_⟩
      · have e : g.map (· % 3) = g.map id := by
          apply List.map_congr_left
          exact fun x hx => Nat.mod_eq_of_lt (hg x hx)
        simpa using e
      · rw [word_minus]; omega
    exact (eq _ hw).mp (h _ hw)
  · exact fun h w hw => (eq w hw).mpr h

/-- The four distinct reduced vectors of the worked example, grouped by j. -/
theorem example_size :
    (lifts 0 (skeleton 7 4) 0 1).length + (lifts 0 (skeleton 7 4).reverse 0 1).length +
    (lifts 0 (skeleton 4 7) 0 0).length + (lifts 0 (skeleton 4 7).reverse 0 0).length = 28 := by
  simp only [lifts_length]
  decide

theorem zero_fibre (r : Nat) :
    ([pad r []] : List (List Bool)).Nodup ∧
    ([pad r []] : List (List Bool)).length = choose (r/3) 0 ∧
    (∀ w : List Bool, w ∈ [pad r []] ↔
      w.count true = 0 ∧ w.count false = r ∧ absDet w = peak 0 r) := by
  refine ⟨by simp, by simp [choose], ?_⟩
  intro w
  rcases decomp w with ⟨k,rfl⟩ | ⟨l,g,t,rfl⟩
  · constructor
    · intro h
      rw [List.mem_singleton.mp h]
      simp [absDet_eq, no_plus]
    · intro h
      have e : k = r := by simpa using h.2.1
      simp [e]
  · have h : word l g t ≠ pad r [] := by
      intro e
      have := congrArg (List.count true) e
      simp at this
    simp [h]

end Signs
end

section -- Tail

namespace Signs

/-- Earliest starting point of the period-three tail, for n = q - 1 ≥ 2. -/
def onset (n : Nat) : Nat := if n % 3 = 0 then n-4 else n-2

theorem shift (n r : Nat) (hn : 2 ≤ n) :
    top n r ≤ top n (r+3) ∧
    (top n r = top n (r+3) ↔
      pick n r = pick n (r+3) ∨ pick n r = n - pick n (r+3)) := by
  have h := pick_ok n r hn
  have h' : ok n (r+3) (pick n r) := by unfold ok at *; omega
  have ha := pick_min n (r+3) _ hn h'
  have he := pick_eq n (r+3) _ hn h'
  unfold top
  omega

private theorem same_pick (n r : Nat) (hn : 2 ≤ n) (hr : onset n ≤ r) :
    pick n r = pick n (r+3) := by
  by_cases ha : n ≤ r+2
  · have hk (j) : ok n r j = ok n (r+3) j := propext (by unfold ok; omega)
    simp only [pick, hk]
  have hk : n % 3 = 0 ∧ n ≤ r+4 := by
    unfold onset at hr
    split at hr <;> omega
  by_cases hb : n = r+3
  · have h : ok n r 0 := by unfold ok; omega
    have h' : ok n (r+3) 0 := by unfold ok; omega
    simp [pick,h,h']
  · have h : ok n r 2 := by unfold ok; omega
    have h' : ok n (r+3) 2 := by unfold ok; omega
    have az : ¬ok n r 0 := by unfold ok; omega
    have bz : ¬ok n (r+3) 0 := by unfold ok; omega
    have an : ¬ok n r n := by unfold ok; omega
    have bn : ¬ok n (r+3) n := by unfold ok; omega
    simp [pick,az,bz,an,bn,h,h']

theorem tail_period (n r : Nat) (hn : 2 ≤ n) (hr : onset n ≤ r) :
    top n r = top n (r+3) :=
  (shift n r hn).2.mpr (.inl (same_pick n r hn hr))

theorem last_jump (n r : Nat) (hn : 2 ≤ n) (hr : onset n = r+1) :
    top n r < top n (r+3) := by
  obtain ⟨h,e⟩ := shift n r hn
  have hd : ¬ (pick n r = pick n (r+3) ∨ pick n r = n - pick n (r+3)) := by
    have ho := pick_ok n r hn
    unfold ok at ho
    unfold onset at hr
    split at hr
    · have hp : pick n (r+3) = n-2 := by
        unfold pick ok
        repeat' first | omega | split
      rw [hp]
      omega
    · have hp : pick n (r+3) = n := by
        unfold pick ok
        repeat' first | omega | split
      rw [hp]
      omega
  omega

theorem exact_onset (n s : Nat) (hn : 2 ≤ n) :
    (∀ r, s ≤ r → peak (n+1) r = peak (n+1) (r+3)) ↔ onset n ≤ s := by
  have he (k : Nat) : peak (n+1) k = top n k := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    rfl
  simp only [he]
  constructor
  · intro h
    by_cases hn' : onset n ≤ s
    · exact hn'
    · have hj := last_jump n (onset n - 1) hn (by omega)
      have := h (onset n - 1) (by omega)
      omega
  · intro h r hr
    exact tail_period n r hn (by omega)

theorem least_period (q s p : Nat) (hq : 3 ≤ q)
    (h : ∀ r, s ≤ r → peak q r = peak q (r+p)) : p % 3 = 0 := by
  have ce (r : Nat) := (fibonacci_ceiling q r (by omega)).2
  have e0 : peak q (s*3) = f (q+2) := (ce _).mpr (by omega)
  have e1 := (h (s*3) (by omega)).symm.trans e0
  have e2 := (h (s*3+p) (by omega)).symm.trans e1
  have a := (ce _).mp e1
  have b := (ce _).mp e2
  omega

end Signs
end

section -- Stern

namespace Signs

/-- Left and right adjacent pairs obtained by successive Stern insertions. -/
def sternPair : List Bool → Int × Int
  | [] => (1,1)
  | false :: w => ((sternPair w).1, (sternPair w).1 + (sternPair w).2)
  | true :: w => ((sternPair w).1 + (sternPair w).2, (sternPair w).2)

/-- Exchange the choice of child whenever the current coordinates are swapped. -/
def translate : List Bool → List Bool
  | [] => []
  | b :: w => (if w.length % 2 = 0 then b else !b) :: translate w

@[simp] theorem translate_length (w) : (translate w).length = w.length := by
  induction w <;> simp_all [translate]

theorem translate_involution (w) : translate (translate w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases h : w.length % 2 = 0 <;> simp [translate, h, ih]

theorem stern_pair (w) : sternPair (translate w) =
    if w.length % 2 = 0 then run w else (run w).swap := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases h : w.length % 2 = 0
    · have e : (w.length+1) % 2 ≠ 0 := by omega
      cases b <;> simp [translate,sternPair,ih,h,e,run]
    · have e : (w.length+1) % 2 = 0 := by omega
      cases b <;> simp [translate,sternPair,ih,h,e,run] <;> omega

theorem stern_insertion (w) :
    (sternPair (translate w)).1 + (sternPair (translate w)).2 = val w := by
  rw [stern_pair]
  split <;> simp [val, Int.add_comm]

end Signs
end

section -- Deficit

namespace Signs

open Blocks

/-- Maximum with positive row weights and both letter counts fixed. -/
def weightedBest (α β : Int) (a b : Nat) : Int :=
  if β ≤ α then β * C a b + (α-β) * X a b else α * C a b + (β-α) * X b a

def deficit (α β : Int) (w : List Bool) : Int :=
  weightedBest α β (w.count false) (w.count true) - (α * (run w).1 + β * (run w).2)

/-- The counts include the current letter. -/
def penalty (d : Int) (a b : Nat) : Int := 2 * max d 0 * f a * f b

theorem penalty_pos (d : Int) (a b : Nat) :
    0 < penalty d a b ↔ 0 < d ∧ 0 < a ∧ 0 < b := by
  unfold penalty
  by_cases hd : 0 < d
  · rw [Int.max_eq_left (by omega)]
    cases a with
    | zero => simp [f]
    | succ a =>
      cases b with
      | zero => simp [f]
      | succ b =>
        have h := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide : (0:Int) < 2) hd)
          (f_pos a)) (f_pos b)
        exact ⟨fun _ => ⟨hd, Nat.succ_pos _, Nat.succ_pos _⟩, fun _ => h⟩
  · rw [Int.max_eq_right (by omega)]
    simp [hd]

theorem deficit_nil (α β : Int) : deficit α β [] = 0 := by
  simp [deficit, weightedBest, C, X, f, run]
  split <;> grind

theorem deficit_start (w : List Bool) :
    deficit 1 1 w = C (w.count false) (w.count true) - val w := by
  simp [deficit, weightedBest, val]

theorem deficit_P (α β : Int) (w : List Bool) (hβ : 0 < β) :
    deficit α β (false :: w) =
      penalty (β-α) (w.count false+1) (w.count true) + deficit (α+β) α w := by
  simp [deficit, run, weightedBest, penalty, show α ≤ α+β by omega]
  rw [stepC, stepX, gap]
  split
  · rw [Int.max_eq_right (by omega)]
    grind
  · rw [Int.max_eq_left (by omega)]
    grind

theorem deficit_B (α β : Int) (w : List Bool) (hα : 0 < α) :
    deficit α β (true :: w) =
      penalty (α-β) (w.count false) (w.count true+1) + deficit β (α+β) w := by
  simp [deficit, run, weightedBest, penalty, show ¬ α+β ≤ β by omega]
  rw [symmC (w.count false) (w.count true+1), stepC, stepX, gap,
      symmC (w.count true) (w.count false)]
  split
  · rw [Int.max_eq_left (by omega)]
    grind
  · rw [Int.max_eq_right (by omega)]
    grind

/-- The row after a letter, and the loss from taking a given next letter. -/
def stepRow (α β : Int) (p : Bool) : Int × Int :=
  if p then (β, α+β) else (α+β, α)

def charge (α β : Int) (p : Bool) (w : List Bool) : Int :=
  penalty (if p then α-β else β-α) ((p::w).count false) ((p::w).count true)

theorem charge_nonneg (α β : Int) (p : Bool) (w : List Bool) :
    0 ≤ charge α β p w := by
  unfold charge penalty
  exact Int.mul_nonneg (Int.mul_nonneg
    (Int.mul_nonneg (by decide : (0:Int) ≤ 2) (by omega)) (f_nonneg _)) (f_nonneg _)

theorem charge_start (p : Bool) (w : List Bool) : charge 1 1 p w = 0 := by
  simp [charge, penalty]

/-- A positive charge occurs exactly at a switch followed later by a return. -/
theorem charge_switch (α β : Int) (hα : 0 < α) (hβ : 0 < β)
    (p q : Bool) (w : List Bool) :
    0 < charge (stepRow α β p).1 (stepRow α β p).2 q w ↔ p ≠ q ∧ 0 < w.count p := by
  cases p <;> cases q <;> simp [charge, stepRow, penalty_pos] <;> omega

def chargeSum (α β : Int) : List Bool → Int
  | [] => 0
  | p :: w => charge α β p w + chargeSum (stepRow α β p).1 (stepRow α β p).2 w

theorem deficit_sum (α β : Int) (w : List Bool) (hα : 0 < α) (hβ : 0 < β) :
    deficit α β w = chargeSum α β w := by
  induction w generalizing α β with
  | nil => exact deficit_nil α β
  | cons p w ih =>
    cases p with
    | false =>
      rw [deficit_P α β w hβ, ih (α+β) α (by omega) hα]
      simp [chargeSum, charge, stepRow]
    | true =>
      rw [deficit_B α β w hα, ih β (α+β) hβ (by omega)]
      simp [chargeSum, charge, stepRow]

theorem exact_loss (w : List Bool) :
    C (w.count false) (w.count true) - val w = chargeSum 1 1 w := by
  rw [← deficit_start]
  exact deficit_sum 1 1 w (by decide) (by decide)

end Signs
end

section -- Small

namespace Signs

/-- Lookup table for positive minus quota r, indexed by q and j = r mod 3. -/
def lowValue (q j : Nat) : Int :=
  match q with
  | 2 => if j = 2 then 0 else 1
  | 3 => if j = 1 then 2 else 3
  | 4 => if j = 0 then 4 else 5
  | _ => 0

/-- Second distinct magnitude for q ≤ 4. A singleton spectrum has no second value. -/
def lowSecond (q r : Nat) : Option Int :=
  if q = 0 ∨ 4 < q ∨ r = 0 ∨ (q = 1 ∧ r%3 ≠ 0) then none else some (lowValue q (r%3))

private theorem small_peak (q r : Nat) (hq : q ≤ 4) : peak q r = peak q (r%3) := by
  match q with
  | 0 | 1 | 2 => simp only [peak, Nat.mod_mod]
  | n+3 =>
    change top (n+2) r = top (n+2) (r%3)
    by_cases h : r%3 = 0
    · simp [top, pick, ok, h]
    · have e (j : Nat) : ok (n+2) r j ↔ ok (n+2) (r%3) j := by
        unfold ok
        omega
      simp only [top, pick, e]

/-- The inner gaps and final gap. The first gap absorbs the unused quota. -/
def sample (q j : Nat) : List Nat × Nat :=
  match q, j with
  | 1, _ => ([], 2)
  | 2, 0 => ([1], 2)
  | 2, 1 => ([0], 1)
  | 2, _ => ([2], 0)
  | 3, 0 => ([1,0], 2)
  | 3, 1 => ([0,0], 1)
  | 3, _ => ([0,0], 2)
  | 4, 0 => ([0,1,0], 2)
  | 4, 1 => ([0,1,0], 0)
  | _, _ => ([0,0,0], 2)

theorem sample_table :
    ∀ a : Fin 5, ∀ c : Fin 3,
    let q := a.val
    let j := c.val
    let s := if j = 0 then 3 else j
    let g := (sample q j).1
    let t := (sample q j).2
    0 < q → (q ≠ 1 ∨ j = 0) →
      g.length + 1 = q ∧ g.sum + t ≤ s ∧
      readV (rot (s - (g.sum+t)) (core g t)) = lowValue q j ∧
      peak q j = lowValue q j + (if q = 4 ∧ j = 0 then 4 else 2) := by
  decide

theorem sample_word (q r : Nat) (hq : q ≤ 4) (hp : 0 < q) (hr : 0 < r)
    (h : q ≠ 1 ∨ r%3 = 0) :
    (∃ w : List Bool, w.count true = q ∧ w.count false = r ∧ absDet w = lowValue q (r%3)) ∧
    peak q r = lowValue q (r%3) + (if q = 4 ∧ r%3 = 0 then 4 else 2) := by
  let g := (sample q (r%3)).1
  let t := (sample q (r%3)).2
  let s := if r%3 = 0 then 3 else r%3
  obtain ⟨ha,hb,hc,hd⟩ := sample_table ⟨q,by omega⟩ ⟨r%3,by omega⟩ hp h
  change g.sum + t ≤ s at hb
  change readV (rot (s-(g.sum+t)) (core g t)) = lowValue q (r%3) at hc
  have hs : s ≤ r ∧ s%3 = r%3 := by unfold s; split <;> omega
  have hmod : (s-(g.sum+t))%3 = (r-(g.sum+t))%3 := by omega
  refine ⟨⟨word (r-(g.sum+t)) g t, ?_, ?_, ?_⟩, ?_⟩
  · rw [word_plus]; exact ha
  · rw [word_minus]; omega
  · rw [absDet_eq,read_word]; simpa only [rot,hmod] using hc
  · rw [small_peak _ _ hq]; exact hd

private theorem pair_parity (w : List Bool) :
    (pair w).1%2 = f (w.length+1)%2 ∧ (pair w).2%2 = f (w.length+2)%2 := by
  induction w with
  | nil => decide
  | cons s w ih =>
    have he : f (w.length+1+2) = f (w.length+1) + f (w.length+2) := by rw [f]
    refine ⟨ih.2,?_⟩
    cases s <;> simp only [pair, List.length_cons, he, Bool.false_eq_true, ite_false, ite_true]
    · rw [Int.sub_emod, ih.1, ih.2, Int.add_emod]
      omega
    · rw [Int.add_comm, Int.add_emod, ih.1, ih.2, ← Int.add_emod]

theorem absDet_parity (w : List Bool) : absDet w % 2 = f (w.length+2) % 2 := by
  have := (pair_parity w).2
  rw [absDet_eq,mag]
  omega

private theorem same_parity (w : List Bool) (q r : Nat)
    (hp : w.count true = q) (hm : w.count false = r) :
    absDet w % 2 = peak q r % 2 := by
  obtain ⟨v,hv,hu,he⟩ := (main_result q r).1
  have hn : w.length = v.length := by
    have := complement_count w
    have := complement_count v
    omega
  rw [← he, absDet_parity, absDet_parity, hn]

private theorem four_loss (w : List Bool) (r : Nat) (hr : r%3 = 0)
    (hp : w.count true = 4) (hm : w.count false = r) (hl : absDet w < peak 4 r) :
    absDet w ≤ 4 := by
  have he : peak 4 r = 8 := by
    rw [small_peak _ _ (by decide),hr]; decide
  have ha := same_parity w 4 r hp hm
  rw [absDet_eq] at hl ha ⊢
  rcases decomp w with ⟨a,rfl⟩ | ⟨l,g,t,rfl⟩
  · simp at hp
  rw [word_plus] at hp
  rw [word_minus] at hm
  have hn : g.length = 3 := by omega
  by_cases hc : clean l g t
  · rw [clean_value l g t hc] at hl
    have hb := bits_count g hc.2.2
    have hu := hc.1
    have hv := hc.2.1
    have hn' : (bits g).length = 3 := (bits_size g).trans hn
    have hx := complement_count (bits g)
    have h : (bits g).count true = 3 ∨ (bits g).count false = 3 := by omega
    rcases h with h | h
    · have hrep := List.replicate_count_eq_of_count_eq_length (h.trans hn'.symm)
      rw [← hrep,h,he] at hl
      exact False.elim ((by decide : ¬ val (List.replicate 3 true) < 8) hl)
    · have hrep := List.replicate_count_eq_of_count_eq_length (h.trans hn'.symm)
      rw [← hrep,h,he] at hl
      exact False.elim ((by decide : ¬ val (List.replicate 3 false) < 8) hl)
  · have h := bad_bound l g t hc
    rw [hn, show f (3+2) = 5 by decide] at h
    omega

theorem small_second (q r : Nat) (hq : q ≤ 4) :
    match lowSecond q r with
    | none => ∀ w : List Bool, w.count true = q → w.count false = r → absDet w = peak q r
    | some d =>
      d < peak q r ∧
      (∃ w : List Bool, w.count true = q ∧ w.count false = r ∧ absDet w = d) ∧
      (∀ w : List Bool, w.count true = q → w.count false = r →
        absDet w < peak q r → absDet w ≤ d) := by
  unfold lowSecond
  by_cases h : q = 0 ∨ 4 < q ∨ r = 0 ∨ (q = 1 ∧ r%3 ≠ 0)
  · rw [ite_eq_left h]
    intro w hp hm
    obtain ⟨v,hv,hu,he⟩ := (main_result q r).1
    have hw := complement_count w
    have ht := complement_count v
    rcases h with h | h | h | ⟨rfl,h⟩
    · have ew := List.replicate_count_eq_of_count_eq_length
        (show w.count false = w.length by omega)
      have ev := List.replicate_count_eq_of_count_eq_length
        (show v.count false = v.length by omega)
      rw [hm] at ew
      rw [hu] at ev
      rw [← ew,ev,he]
    · omega
    · have ew := List.replicate_count_eq_of_count_eq_length
        (show w.count true = w.length by omega)
      have ev := List.replicate_count_eq_of_count_eq_length
        (show v.count true = v.length by omega)
      rw [hp] at ew
      rw [hv] at ev
      rw [← ew,ev,he]
    · have ha := same_parity w 1 r hp hm
      have hb := ((main_result 1 r).2 w hp hm).1
      have hc : 0 ≤ absDet w := by rw [absDet_eq,mag]; omega
      have hd : peak 1 r = 1 := by simp [peak,h]
      omega
  · rw [ite_eq_right h]
    obtain ⟨hw,hs⟩ := sample_word q r hq (by omega) (by omega) (by omega)
    refine ⟨by split at hs <;> omega,hw,?_⟩
    intro w hp hm hl
    split at hs
    next h =>
      obtain ⟨rfl,hr⟩ := h
      rw [hr]
      exact four_loss w r hr hp hm hl
    next =>
      have := same_parity w q r hp hm
      omega

theorem small_tie :
    lowSecond 4 2 = some 5 ∧
    clean 0 [1,0,1] 0 ∧ ¬clean 0 [0,0,0] 2 ∧
    absDet (word 0 [1,0,1] 0) = 5 ∧ absDet (word 0 [0,0,0] 2) = 5 := by
  simp [absDet_eq, clean, good]
  decide

end Signs
end

section -- Shape

namespace Signs

def sandwich (p : Bool) (i b k : Nat) : List Bool :=
  List.replicate i p ++ List.replicate b (!p) ++ List.replicate k p

def triCost (i b k : Nat) : Int := f (i+k)*f b + 2*f i*f b*f k

end Signs
end

section -- Cuts

namespace Signs

theorem sandwich_counts (p : Bool) (i b k : Nat) :
    (sandwich p i b k).count p = i+k ∧ (sandwich p i b k).count (!p) = b ∧
    (sandwich p i b k).length = i+b+k := by
  cases p <;> simp [sandwich, List.count_replicate, Nat.add_assoc]

def bestCut (i k : Nat) : Prop := i+k = 2 ∨ i = 2 ∨ k = 2

theorem split_strict (i b k : Nat) (hi : 0 < i) (hb : 0 < b) (hk : 0 < k)
    (h : ¬ bestCut i k) : triCost 2 b (i+k-2) < triCost i b k := by
  unfold bestCut at h
  have e := betterTwo (i+k) i hi (by omega) (by omega) (by omega) (by omega)
  unfold cost at e
  rw [show i+k-i=k by omega] at e
  have hb' : 0 < f b := by cases b with
    | zero => omega
    | succ d => exact f_pos d
  have lt := Int.mul_lt_mul_of_pos_left e (Int.mul_pos (by decide : (0:Int)<2) hb')
  unfold triCost
  rw [show 2+(i+k-2)=i+k by omega]
  grind

def available (n r : Nat) (w : List Bool) : Prop :=
  w.length = n ∧ ok n r (w.count true)

theorem available_clean (l g t) (hc : clean l g t) :
    available g.length (l+(g.sum+t)) (bits g) := by
  have a := bits_count g hc.2.2
  have b := complement_count (bits g)
  rw [bits_size] at b
  have hl := hc.1
  have ht := hc.2.1
  exact ⟨bits_size g, by unfold ok; omega⟩

theorem lift_available (n r w) (hw : available n r w) :
    ∃ v : List Bool, v.count true = n+1 ∧ v.count false = r ∧ absDet v = val w := by
  let g := w.map (fun p => if p then 1 else 0 : Bool → Nat)
  have e : bits g = w := by
    unfold g bits
    rw [List.map_map]
    have eq : ((fun (k : Nat) => decide (k % 3 = 1)) ∘
        (fun p => if p then 1 else 0 : Bool → Nat)) = id := by
      funext p
      cases p <;> rfl
    simp [eq]
  have hg : ∀ k ∈ g, k % 3 ≠ 2 := by
    intro k hk
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hk
    cases p <;> decide
  have sum : g.sum = w.count true := by
    unfold g
    clear e hg hw
    induction w with
    | nil => rfl
    | cons p w ih => cases p <;> simp [ih, Nat.add_comm]
  have ht := hw.2
  unfold ok at ht
  have hc : clean (r-w.count true) g 0 := ⟨by omega, rfl, hg⟩
  refine ⟨word (r-w.count true) g 0, ?_, ?_, ?_⟩
  · rw [word_plus, ← bits_size, e, hw.1]
  · rw [word_minus, sum]; omega
  · rw [absDet_eq, clean_value _ _ _ hc, e]

end Signs
end

section -- Runs

namespace Signs

open Blocks

private def side (p : Bool) (w : List Bool) := if p then (run w).2 else (run w).1

private theorem side_same (p : Bool) (w) : side p (p :: w) = val w := by
  cases p <;> rfl

private theorem side_opp (p : Bool) (w) : side p ((!p) :: w) = side (!p) w := by
  cases p <;> rfl

private theorem plus_side (p : Bool) (w) : val (p :: w) = val w + side p w := by
  cases p <;> simp [val, run, side, Int.add_comm]

private theorem prefix_val (p : Bool) (i : Nat) (w : List Bool) :
    val (List.replicate i p ++ w) = f i * side p w + f (i+1) * val w := by
  induction i generalizing w with
  | zero => simp [f]
  | succ i ih =>
    rw [List.replicate_succ', List.append_assoc, List.singleton_append, ih, side_same,
        plus_side, show f (i.succ+1) = f i + f (i+1) by rw [f]]
    grind

private theorem block_side (p : Bool) (a b : Nat) :
    val (List.replicate a p ++ List.replicate b (!p)) = C a b ∧
    side p (List.replicate a p ++ List.replicate b (!p)) = X a b := by
  let w := List.replicate a p ++ List.replicate b (!p)
  cases p
  · have h := (joint_equality w).1
    simp [w, List.count_replicate] at h
    exact h
  · have h := (joint_equality w).2
    simp [w, List.count_replicate] at h
    rw [symmC]
    exact h

private theorem block_loss (p : Bool) (a b : Nat) :
    side p (List.replicate b (!p) ++ List.replicate a p) =
      X a b - 2 * (f b * f a) := by
  cases b with
  | zero => simpa [f] using (block_side p a 0).2
  | succ b =>
    rw [List.replicate_succ, List.cons_append, side_opp, gap]
    have h := (block_side (!p) b a).2
    rw [Bool.not_not] at h
    rw [h]
    omega

/-- In a word with exactly two changes, the cost of splitting the outer letter
is twice the product of the Fibonacci numbers of the three run lengths. -/
theorem sandwich_val (p : Bool) (i b k : Nat) :
    val (sandwich p i b k) = f (i+b+k+3) - triCost i b k := by
  have total := (block_side p (i+k) b).1
  rw [← List.replicate_append_replicate, List.append_assoc, prefix_val,
      (block_side p k b).1, (block_side p k b).2, formula (i+k) b] at total
  have h := (block_side (!p) b k).1
  rw [Bool.not_not, symmC] at h
  rw [sandwich, List.append_assoc, prefix_val, block_loss, h, triCost,
      show i+b+k = i+k+b by omega]
  grind

private theorem side_goal (p : Bool) (w : List Bool) (α β : Int)
    (hα : 0 < α) (hβ : 0 < β) :
    α * val w + β * side p w ≤ α * C (w.count p) (w.count (!p)) + β * X (w.count p) (w.count (!p)) ∧
    (α * val w + β * side p w = α * C (w.count p) (w.count (!p)) + β * X (w.count p) (w.count (!p)) ↔
      w = List.replicate (w.count p) p ++ List.replicate (w.count (!p)) (!p)) := by
  cases p
  · have h := weighted_left w (α+β) α hα (by omega)
    rw [show α+β-α = β by omega] at h
    rw [show α * val w + β * side false w =
          (α+β) * (run w).1 + α * (run w).2 by simp [val, side]; grind]
    exact h
  · have h := weighted_right w α (α+β) hα (by omega)
    rw [show α+β-α = β by omega, symmC] at h
    rw [show α * val w + β * side true w =
          α * (run w).1 + (α+β) * (run w).2 by simp [val, side]; grind]
    exact h

private theorem after_turn (p : Bool) (i : Nat) (w : List Bool) :
    val (List.replicate i p ++ ((!p) :: w)) =
      f (i+1) * val w + f (i+2) * side (!p) w := by
  rw [prefix_val, plus_side, side_opp, show f (i+2) = f i + f (i+1) by rw [f]]
  grind

/-- For a prescribed first run and switch, the best continuation is unique. -/
theorem turn_max (p : Bool) (i : Nat) (w : List Bool) :
    val (List.replicate i p ++ ((!p) :: w)) ≤
      val (sandwich p i (w.count (!p) + 1) (w.count p)) ∧
    (val (List.replicate i p ++ ((!p) :: w)) =
      val (sandwich p i (w.count (!p) + 1) (w.count p)) →
      List.replicate i p ++ ((!p) :: w) = sandwich p i (w.count (!p) + 1) (w.count p)) := by
  have h := side_goal (!p) w (f (i+1)) (f (i+2)) (f_pos i) (f_pos (i+1))
  have c := block_side (!p) (w.count (!p)) (w.count p)
  rw [Bool.not_not] at h c
  rw [sandwich, List.append_assoc, List.replicate_succ, List.cons_append,
      after_turn, after_turn, c.1, c.2]
  refine ⟨h.1, fun e => ?_⟩
  exact congrArg (fun s => List.replicate i p ++ ((!p) :: s)) (h.2.mp e)

private theorem peel (p : Bool) (w : List Bool) :
    ∃ (i : Nat) (v : List Bool), w = List.replicate i p ++ v ∧
      (v = [] ∨ ∃ t, v = (!p) :: t) := by
  induction w with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons q w ih =>
    by_cases h : p = q
    · obtain ⟨i,v,rfl,hv⟩ := ih
      exact ⟨i+1, v, by rw [List.replicate_succ, h, List.cons_append], hv⟩
    · exact ⟨0, q :: w, rfl, Or.inr ⟨w, by cases q <;> cases p <;> simp_all⟩⟩

private theorem sorted_block (p : Bool) (a b : Nat) :
    Sorted (List.replicate a p ++ List.replicate b (!p)) := by
  cases p <;> simp [Sorted, List.count_replicate]

private theorem other_only {p : Bool} {v : List Bool} (h : v.count p = 0) :
    v = List.replicate v.length (!p) := by
  apply List.eq_replicate_of_mem
  intro b hb
  have : b ≠ p := fun e => List.count_eq_zero.mp h (e ▸ hb)
  cases b <;> cases p <;> simp_all

/-- The first-run bound reduces any non-block word to three runs of the same
letter counts. Equality forces the original word to equal this competitor. -/
theorem first_run (w : List Bool) (h : ¬ Sorted w) :
    ∃ (p : Bool) (i b k : Nat), 0 < i ∧ 0 < b ∧ 0 < k ∧
      w.count p = i+k ∧ w.count (!p) = b ∧
      val w ≤ val (sandwich p i b k) ∧
      (val w = val (sandwich p i b k) → w = sandwich p i b k) := by
  cases w with
  | nil => exact False.elim (h (by simp [Sorted]))
  | cons p w =>
    obtain ⟨i, v, rfl, hv⟩ := peel p w
    rw [← List.cons_append, ← List.replicate_succ] at h ⊢
    rcases hv with rfl | ⟨t, rfl⟩
    · exact False.elim (h (sorted_block p (i+1) 0))
    have ht : 0 < t.count p := by
      by_cases e : 0 < t.count p
      · exact e
      have eq := other_only (show t.count p = 0 by omega)
      apply False.elim
      apply h
      rw [eq, ← List.replicate_succ]
      exact sorted_block p (i+1) (t.length+1)
    refine ⟨p, i+1, t.count (!p) + 1, t.count p, by omega, by omega,
      ht, ?_, ?_, turn_max p (i+1) t⟩
    · cases p <;> simp
    · cases p <;> simp [List.count_replicate]

end Signs
end

section -- Products

namespace Signs

private theorem fib_back (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    f (a+b-1) = f (a-1)*f (b-1) + f a*f b := by
  have h := (Blocks.fibSum (a-1) (b-1)).1
  rwa [show a-1+(b-1)+1 = a+b-1 by omega,
    show a-1+1 = a by omega, show b-1+1 = b by omega] at h

theorem band_cost (n j : Nat) (_hn : 2 ≤ n) (hj : j ≤ n) :
    cost n j ≤ f (n-1) := by
  unfold cost
  by_cases he : j = 0 ∨ j = n
  · rcases he with he | he <;> simpa [he, f] using f_nonneg (n-1)
  · have h := fib_back j (n-j) (by omega) (by omega)
    rw [Nat.add_sub_of_le hj] at h
    have := Int.mul_nonneg (f_nonneg (j-1)) (f_nonneg (n-j-1))
    omega

private theorem fib_inc (i : Nat) :
    f i ≤ f (i+1) ∧ (f i = f (i+1) → i = 1) := by
  cases i with
  | zero => decide
  | succ i =>
    change f (i+1) ≤ f (i+2) ∧ (f (i+1) = f (i+2) → i+1 = 1)
    rw [show f (i+2) = f i + f (i+1) by rw [f]]
    have := f_nonneg i
    constructor
    · omega
    · intro h
      have h0 : f i = 0 := by omega
      cases i with
      | zero => rfl
      | succ j => have := f_pos j; omega

private theorem prod_inc {u v x y : Int}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 < x) (hy : 0 < y)
    (a : u ≤ x) (b : v ≤ y) :
    u*v ≤ x*y ∧ (u*v = x*y → u = x ∧ v = y) := by
  constructor
  · exact Int.mul_le_mul a b hv (by omega)
  · intro h
    constructor
    · by_cases hux : u = x
      · exact hux
      have := Int.mul_le_mul_of_nonneg_left b hu
      have := Int.mul_lt_mul_of_pos_right (show u < x by omega) hy
      omega
    · by_cases hvy : v = y
      · exact hvy
      have := Int.mul_le_mul_of_nonneg_right a hv
      have := Int.mul_lt_mul_of_pos_left (show v < y by omega) hx
      omega

/-- Both bounds are sharp only for the pair of indices (1,1). -/
private theorem outer (i k : Nat) :
    2*(f i*f k) ≤ f (i+k+1) ∧
    f (i+k+1) ≤ 2*(f (i+1)*f (k+1)) ∧
    (2*(f i*f k) = f (i+k+1) ∨ f (i+k+1) = 2*(f (i+1)*f (k+1)) →
      i = 1 ∧ k = 1) := by
  obtain ⟨hi,ei⟩ := fib_inc i
  obtain ⟨hk,ek⟩ := fib_inc k
  obtain ⟨hp,ep⟩ := prod_inc (f_nonneg i) (f_nonneg k) (f_pos i) (f_pos k) hi hk
  have := (Blocks.fibSum i k).1
  refine ⟨by omega, by omega, ?_⟩
  intro h
  obtain ⟨a,b⟩ := ep (by omega)
  exact ⟨ei a, ek b⟩

theorem tri_band (i b k : Nat) (hi : 0 < i) (hb : 0 < b) (hk : 0 < k) :
    f (i+b+k-1) ≤ triCost i b k ∧
      (triCost i b k = f (i+b+k-1) ↔ i=2 ∧ b=2 ∧ k=2) := by
  have hsum := fib_back (i+k) b (by omega) hb
  rw [show i+k+b = i+b+k by omega] at hsum
  have ho := outer (i-1) (k-1)
  rw [show i-1+(k-1)+1 = i+k-1 by omega, show i-1+1 = i by omega,
    show k-1+1 = k by omega] at ho
  have hi' := f_pos (i-1)
  have hk' := f_pos (k-1)
  have hb' := f_pos (b-1)
  have hf := fib_inc (b-1)
  rw [show i-1+1 = i by omega] at hi'
  rw [show k-1+1 = k by omega] at hk'
  rw [show b-1+1 = b by omega] at hb' hf
  obtain ⟨hprod,eprod⟩ := prod_inc (f_nonneg (i+k-1)) (f_nonneg (b-1))
    (Int.mul_pos (by decide : (0:Int) < 2) (Int.mul_pos hi' hk')) hb' ho.2.1 hf.1
  have hc : triCost i b k = f (i+k)*f b + 2*(f i*f k)*f b := by
    unfold triCost
    grind
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    obtain ⟨he,be⟩ := eprod (by omega)
    obtain ⟨ie,ke⟩ := ho.2.2 (Or.inr he)
    have := hf.2 be
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    decide

theorem tri_floor (i b k : Nat) (_hi : 0 < i) (_hb : 0 < b) (_hk : 0 < k)
    (hn : 4 ≤ i+b+k) : triCost i b k < f (i+b+k+1) := by
  have hsum := (Blocks.fibSum (i+k) b).1
  rw [show i+k+b = i+b+k by omega] at hsum
  have ho := outer i k
  have hf := fib_inc b
  have nn := Int.mul_nonneg (f_nonneg i) (f_nonneg k)
  obtain ⟨hprod,eprod⟩ := prod_inc (by omega : 0 ≤ 2*(f i*f k)) (f_nonneg b)
    (f_pos (i+k)) (f_pos b) ho.1 hf.1
  have hc : triCost i b k = f (i+k)*f b + 2*(f i*f k)*f b := by
    unfold triCost
    grind
  by_cases h : triCost i b k < f (i+b+k+1)
  · exact h
  obtain ⟨he,be⟩ := eprod (by omega)
  obtain ⟨ie,ke⟩ := ho.2.2 (Or.inl he)
  have := hf.2 be
  omega

end Signs
end

section -- Band

namespace Signs

def threshold (n : Nat) := f (n+3) - f (n-1)

theorem threshold_gt (n : Nat) (hn : 2 ≤ n) : f (n+2) < threshold n := by
  have e := cost_small n 1 (by omega)
  simp only [cost, show f 1 = 1 by decide, Int.one_mul] at e
  unfold threshold
  rw [show f (n+3) = f (n+1) + f (n+2) by rw [f]]
  omega

theorem block_level (w : List Bool) (hn : 2 ≤ w.length) (hs : Sorted w) :
    threshold w.length ≤ val w := by
  have h := complement_count w
  have e := band_cost w.length (w.count true) hn (by omega)
  unfold cost at e
  rw [show w.length - w.count true = w.count false by omega] at e
  rw [(block_eq w).mpr hs, threshold]
  omega

theorem matrix_band (w : List Bool) (hn : 2 ≤ w.length) :
    threshold w.length ≤ val w ↔ Sorted w ∨ ∃ p, w = sandwich p 2 2 2 := by
  constructor
  · intro hw
    by_cases hs : Sorted w
    · exact .inl hs
    obtain ⟨p,i,b,k,hi,hb,hk,hp,hb',hu,he⟩ := first_run w hs
    have hl : w.length = i+b+k := by
      have := complement_count w
      cases p <;> simp only [Bool.not_false, Bool.not_true] at * <;> omega
    have h := tri_band i b k hi hb hk
    rw [hl,threshold] at hw
    rw [sandwich_val] at hu he
    obtain ⟨rfl,rfl,rfl⟩ := h.2.mp (by omega)
    exact .inr ⟨p, he (by omega)⟩
  · rintro (hs | ⟨p,rfl⟩)
    · exact block_level w hn hs
    · rw [sandwich_val,(sandwich_counts p 2 2 2).2.2, threshold]
      decide

theorem determinant_band (l g t) (hn : 2 ≤ g.length) :
    threshold g.length ≤ absDet (word l g t) ↔
    clean l g t ∧ (Sorted (bits g) ∨ ∃ p, bits g = sandwich p 2 2 2) := by
  rw [absDet_eq]
  by_cases hc : clean l g t
  · rw [clean_value _ _ _ hc, ← matrix_band _ (by rw [bits_size]; exact hn), bits_size]
    simp [hc]
  · have := bad_bound l g t hc
    have := threshold_gt _ hn
    exact ⟨fun _ => by omega, fun h => False.elim (hc h.1)⟩

theorem exceptional_tie :
    peak 7 4 = 31 ∧ threshold 6 = 29 ∧
    val (sandwich true 2 2 2) = 29 ∧ val (List.replicate 5 false ++ [true]) = 29 := by
  decide

end Signs
end

section -- Parity

namespace Signs

private theorem shift_difference (d m : Nat) :
    f (d+m) * f (m+2) - f m * f (d+m+2) = (-1 : Int)^(m+2) * f d := by
  induction m with
  | zero => simp [f]
  | succ m ih =>
    rw [Nat.add_succ, show m.succ+2 = (m+2).succ by omega, Int.pow_succ,
      show f (m+2).succ = f (m+1) + f (m+2) by rw [f],
      show f ((d+m).succ+2) = f (d+m+1) + f (d+m+2) by rw [f],
      show f (m+2) = f m + f (m+1) by rw [f],
      show f (d+m+2) = f (d+m) + f (d+m+1) by rw [f]] at *
    grind

/-- Difference of the two Fibonacci products at the optimal cuts when both
multiplicities are at least three. -/
theorem split_difference (a b : Nat) (hab : b ≤ a) (hb : 3 ≤ b) :
    f (a-2) * f b - f (b-2) * f a = (-1 : Int)^b * f (a-b) := by
  have e := shift_difference (a-b) (b-2)
  rwa [show a-b+(b-2) = a-2 by omega, show b-2+2 = b by omega, show a-2+2 = a by omega] at e

/-- With a minority of size two the minority cut is forced to be (1,1). -/
theorem split_two (a : Nat) (ha : 3 ≤ a) : f (a-2) * f 2 < 1 * f a := by
  have h : f a = f (a-2) + f (a-2+1) := by
    rw [← show f (a-2+2) = f (a-2) + f (a-2+1) by rw [f], show a-2+2 = a by omega]
  have := f_pos (a-2)
  rw [show f 2 = 1 by decide, Int.mul_one, Int.one_mul]
  omega

private theorem neg_pow (b : Nat) : (-1 : Int)^b = if b % 2 = 0 then 1 else -1 := by
  have h : (-1 : Int)^(2*(b/2)) = 1 := by
    rw [Int.pow_mul, show (-1 : Int)^2 = 1 by decide, Int.one_pow]
  split
  · exact (show 2*(b/2) = b by omega) ▸ h
  · have e : b = (2*(b/2)).succ := by omega
    conv => lhs; arg 2; rw [e]
    rw [Int.pow_succ, h, Int.one_mul]

/-- Equality occurs exactly for matching counts. Otherwise the parity of the
smaller count determines which of the two cuts gives a smaller loss. -/
theorem split_parity (a b : Nat) (hab : b ≤ a) (hb : 3 ≤ b) :
    (f (a-2) * f b = f (b-2) * f a ↔ a = b) ∧
    (f (a-2) * f b < f (b-2) * f a ↔ b < a ∧ b % 2 = 1) ∧
    (f (b-2) * f a < f (a-2) * f b ↔ b < a ∧ b % 2 = 0) := by
  by_cases e : a = b
  · subst a
    simp
  have pos := f_pos (a-b-1)
  rw [show a-b-1+1 = a-b by omega] at pos
  have h := split_difference a b hab hb
  rw [neg_pow] at h
  split at h <;> simp only [Int.one_mul, Int.neg_mul] at h <;> omega

end Signs
end

section -- Runner

namespace Signs

def cutWord (w : List Bool) : Prop :=
  ∃ p i b k, 0 < i ∧ 0 < b ∧ 0 < k ∧ bestCut i k ∧ w = sandwich p i b k

def blockVal (w : List Bool) : Int :=
  f (w.length+3) - f (w.count true) * f (w.count false)

theorem sandwich_lt (p i b k) (hi : 0 < i) (hb : 0 < b) (hk : 0 < k) :
    val (sandwich p i b k) < blockVal (sandwich p i b k) := by
  have pos (t : Nat) (ht : 0 < t) : 0 < f t := by
    cases t with
    | zero => omega
    | succ t => exact f_pos t
  have e := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2)
    (pos i hi)) (pos b hb)) (pos k hk)
  have h := sandwich_counts p i b k
  rw [sandwich_val, blockVal, h.2.2, triCost]
  cases p <;> simp only [Bool.not_false, Bool.not_true] at h <;> rw [h.1,h.2.1] <;>
    grind

theorem same_block (w v : List Bool) (hl : w.length = v.length)
    (ht : w.count true = v.count true) : blockVal w = blockVal v := by
  have := complement_count w
  have := complement_count v
  rw [blockVal,blockVal,hl,ht,show w.count false = v.count false by omega]

theorem compress (w : List Bool) (h : ¬Sorted w) :
    ∃ v, cutWord v ∧ v.length = w.length ∧ v.count true = w.count true ∧
      val w ≤ val v ∧ val v < blockVal v ∧ (val w = val v → w = v) := by
  obtain ⟨p,i,b,k,hi,hb,hk,hp,hb',hu,he⟩ := first_run w h
  have same (a c) (eq : a+c = i+k) :
      (sandwich p a b c).length = w.length ∧ (sandwich p a b c).count true = w.count true := by
    have hv := sandwich_counts p a b c
    have := complement_count w
    cases p <;> simp only [Bool.not_false,Bool.not_true] at * <;> constructor <;> omega
  by_cases hs : bestCut i k
  · have hv := same i k rfl
    exact ⟨_,⟨p,i,b,k,hi,hb,hk,hs,rfl⟩,hv.1,hv.2,hu,sandwich_lt p i b k hi hb hk,he⟩
  have lt := split_strict i b k hi hb hk hs
  unfold bestCut at hs
  have hv := same 2 (i+k-2) (by omega)
  have better : val w < val (sandwich p 2 b (i+k-2)) := by
    rw [sandwich_val] at hu
    rw [sandwich_val,show 2+b+(i+k-2)+3 = i+b+k+3 by omega]; omega
  exact ⟨_,⟨p,2,b,i+k-2,by omega,hb,by omega,.inr (.inl rfl),rfl⟩,
    hv.1,hv.2,by omega,sandwich_lt p 2 b _ (by omega) hb (by omega),by omega⟩

def candidate (n r : Nat) (w : List Bool) : Prop :=
  available n r w ∧ val w < top n r ∧
  (Sorted w ∨ (blockVal w = top n r ∧ cutWord w))

theorem block_top {n r w} (hn : 2 ≤ n) (h : available n r w) :
    blockVal w ≤ top n r := by
  have hcost := pick_min n r _ hn h.2
  have hl := h.1
  have := complement_count w
  unfold blockVal top
  rw [hl, show w.count false = n - w.count true by omega]
  unfold cost at *
  omega

theorem dominate {n r w} (hn : 2 ≤ n) (h : available n r w) (hv : val w < top n r) :
    ∃ v, candidate n r v ∧ val w ≤ val v ∧ (val w = val v → w = v) := by
  by_cases hs : Sorted w
  · exact ⟨w,⟨h,hv,.inl hs⟩,Int.le_refl _,fun _ => rfl⟩
  have hb := block_top hn h
  by_cases he : blockVal w = top n r
  · obtain ⟨v,hc,hl,ht,hu,hb',heq⟩ := compress w hs
    have ht' := (same_block v w hl ht).trans he
    exact ⟨v,⟨⟨hl.trans h.1,ht ▸ h.2⟩,by omega,.inr ⟨ht',hc⟩⟩,hu,heq⟩
  let v := List.replicate (w.count false) false ++ List.replicate (w.count true) true
  have hl : v.length = w.length := by simp [v]; have := complement_count w; omega
  have ht : v.count true = w.count true := by simp [v,List.count_replicate]
  have hsort : Sorted v := .inl (by simp [v,List.count_replicate])
  have eq : val v = blockVal w := ((block_eq v).mpr hsort).trans (same_block v w hl ht)
  have le : val w ≤ blockVal w := block_bound w
  have ne : val w ≠ blockVal w := fun e => hs ((block_eq w).mp e)
  exact ⟨v,⟨⟨hl.trans h.1, by rw [ht]; exact h.2⟩,by omega,.inl hsort⟩,by omega,by omega⟩

theorem candidate_floor {n r w} (hn : 4 ≤ n) (h : candidate n r w) : f (n+2) < val w := by
  have hl := h.1.1
  rcases h.2.2 with hs | ⟨_,p,i,b,k,hi,hb,hk,_,rfl⟩
  · have := block_level w (by omega) hs
    rw [hl] at this
    have := threshold_gt n (by omega)
    omega
  · rw [(sandwich_counts p i b k).2.2] at hl
    subst n
    have := tri_floor i b k hi hb hk hn
    rw [sandwich_val, show f (i+b+k+3) = f (i+b+k+1) + f (i+b+k+2) by rw [f]]
    omega

theorem candidate_exists (n r) (hn : 4 ≤ n) (hr : 0 < r) : ∃ w, candidate n r w := by
  obtain ⟨j,hj,hpos,hlt⟩ : ∃ j, ok n r j ∧ 0 < j ∧ j < n := by
    exact ⟨if r%3 = 0 then 3 else r%3, by unfold ok; split <;> omega,
      by split <;> omega, by split <;> omega⟩
  suffices ∃ w, available n r w ∧ val w < blockVal w by
    obtain ⟨w,hw,hv⟩ := this
    have := block_top (by omega) hw
    obtain ⟨v,hc,_⟩ := dominate (by omega) hw (by omega)
    exact ⟨v,hc⟩
  by_cases e : j = 1
  · subst j
    refine ⟨_,⟨?_,?_⟩, sandwich_lt false 1 1 (n-2) (by decide) (by decide) (by omega)⟩
    · simp [sandwich]; omega
    · simpa [sandwich,List.count_replicate] using hj
  · refine ⟨_,⟨?_,?_⟩, sandwich_lt true 1 (n-j) (j-1) (by decide) (by omega) (by omega)⟩
    · simp [sandwich]; omega
    · rw [(sandwich_counts true 1 (n-j) (j-1)).1,show 1+(j-1)=j by omega]; exact hj

def isSecond (q r : Nat) (w : List Bool) : Prop :=
  w.count true = q ∧ w.count false = r ∧ absDet w < peak q r ∧
  ∀ v : List Bool, v.count true = q → v.count false = r →
    absDet v < peak q r → absDet v ≤ absDet w

def bestCandidate (n r : Nat) (u : List Bool) : Prop :=
  candidate n r u ∧ ∀ v, candidate n r v → val v ≤ val u

private theorem peak_top (n r) (hn : 2 ≤ n) : peak (n+1) r = top n r := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  rfl

theorem below_dominated (n r w) (hn : 4 ≤ n) (hr : 0 < r)
    (hp : w.count true = n+1) (hm : w.count false = r) (hw : absDet w < top n r) :
    ∃ v, candidate n r v ∧ absDet w ≤ val v ∧
      (absDet w = val v → ∃ l g t, w = word l g t ∧ clean l g t ∧ bits g = v) := by
  rcases decomp w with ⟨a,rfl⟩ | ⟨l,g,t,rfl⟩
  · simp at hp
  rw [word_plus] at hp
  rw [word_minus] at hm
  have hl : g.length = n := by omega
  rw [absDet_eq] at hw ⊢
  by_cases hc : clean l g t
  · have e := available_clean l g t hc
    rw [hl,hm] at e
    rw [clean_value _ _ _ hc] at hw ⊢
    obtain ⟨v,hv,hs,he⟩ := dominate (by omega) e hw
    exact ⟨v,hv,hs,fun h => ⟨l,g,t,rfl,hc,he h⟩⟩
  · obtain ⟨v,hv⟩ := candidate_exists n r hn hr
    have := candidate_floor hn hv
    have hh := bad_bound _ _ _ hc
    rw [hl] at hh
    exact ⟨v,hv,by omega,by omega⟩

theorem second_iff (n r w) (hn : 4 ≤ n) (hr : 0 < r) :
    isSecond (n+1) r w ↔ w.count true = n+1 ∧ w.count false = r ∧
    ∃ l g t, w = word l g t ∧ clean l g t ∧ bestCandidate n r (bits g) := by
  unfold isSecond
  rw [peak_top n r (by omega)]
  constructor
  · rintro ⟨hp,hm,hw,hmax⟩
    have h : ∀ v, candidate n r v → val v ≤ absDet w := by
      intro v hv
      obtain ⟨u,hu,hu',eq⟩ := lift_available n r v hv.1
      rw [← eq]
      exact hmax u hu hu' (by rw [eq]; exact hv.2.1)
    obtain ⟨v,hv,hle,he⟩ := below_dominated n r w hn hr hp hm hw
    have hh := h v hv
    have eq : absDet w = val v := by omega
    obtain ⟨l,g,t,ew,hc,rfl⟩ := he eq
    rw [eq] at h
    exact ⟨hp,hm,l,g,t,ew,hc,hv,h⟩
  · rintro ⟨hp,hm,l,g,t,rfl,hc,hb⟩
    refine ⟨hp,hm,?_,?_⟩
    · rw [absDet_eq,clean_value _ _ _ hc]; exact hb.1.2.1
    · intro v hv hv' e
      obtain ⟨u,hu,hle,_⟩ := below_dominated n r v hn hr hv hv' e
      rw [absDet_eq (word l g t),clean_value _ _ _ hc]
      exact Int.le_trans hle (hb.2 u hu)

private theorem finite_max (P : List Bool → Prop) (s : List (List Bool))
    (h : ∃ u ∈ s, P u) : ∃ u ∈ s, P u ∧ ∀ v ∈ s, P v → val v ≤ val u := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    by_cases h' : ∃ u ∈ s, P u
    · obtain ⟨u,hu,hu',hb⟩ := ih h'
      by_cases e : P a ∧ val u < val a
      · refine ⟨a,by simp,e.1,?_⟩
        intro v hv hv'
        rcases List.mem_cons.mp hv with rfl | hvs
        · omega
        · have := hb v hvs hv'; omega
      · refine ⟨u,List.mem_cons_of_mem _ hu,hu',?_⟩
        intro v hv hv'
        rcases List.mem_cons.mp hv with rfl | hvs
        · exact Int.le_of_not_gt (fun e' => e ⟨hv',e'⟩)
        · exact hb v hvs hv'
    · obtain ⟨u,hu,hu'⟩ := h
      refine ⟨u,hu,hu',?_⟩
      intro v hv hv'
      have eq (w) (hw : w ∈ a::s) (hp : P w) : w = a :=
        (List.mem_cons.mp hw).resolve_right (fun hm => h' ⟨w,hm,hp⟩)
      rw [eq _ hu hu',eq _ hv hv']
      exact Int.le_refl _

theorem second_exists (n r) (hn : 4 ≤ n) (hr : 0 < r) :
    ∃ w, isSecond (n+1) r w := by
  obtain ⟨u,hu⟩ := candidate_exists n r hn hr
  obtain ⟨v,_,hv,hmax⟩ := finite_max (candidate n r) (masks n)
    ⟨u,(mem_masks u n).mpr hu.1.1,hu⟩
  obtain ⟨w,hp,hm,he⟩ := lift_available n r v hv.1
  refine ⟨w,hp,hm,?_,?_⟩
  · rw [he,peak_top _ _ (by omega)]; exact hv.2.1
  · intro x hx hx' h
    rw [peak_top _ _ (by omega)] at h
    obtain ⟨y,hy,hle,_⟩ := below_dominated n r x hn hr hx hx' h
    rw [he]
    exact Int.le_trans hle (hmax _ ((mem_masks y n).mpr hy.1.1) hy)

theorem no_second_zero (q w) : ¬isSecond q 0 w := by
  rintro ⟨hp,hm,hw,_⟩
  obtain ⟨u,hpu,hmu,he⟩ := attainable q 0
  have uniq (v : List Bool) (hv : v.count false = 0) : v = List.replicate (v.count true) true := by
    induction v with
    | nil => rfl
    | cons p v ih =>
      cases p with
      | false => simp at hv
      | true => simp at hv; simp [List.replicate_succ, ← ih hv]
  have eq : w = u := by
    exact (uniq w hm).trans (by rw [hp,← hpu]; exact (uniq u hmu).symm)
  rw [eq,absDet_eq,he] at hw
  omega

end Signs
end

section -- Fixed

namespace Signs

def cutFactor (m : Nat) := if m = 2 then (1 : Int) else f (m-2)

theorem cut_product (i k : Nat) (hi : 0 < i) (hk : 0 < k) :
    cutFactor (i+k) ≤ f i * f k ∧ (f i * f k = cutFactor (i+k) ↔ bestCut i k) := by
  have two : f 2 = 1 := by decide
  by_cases h : i+k = 2
  · have : i = 1 := by omega
    have : k = 1 := by omega
    subst i k; unfold bestCut; decide
  rw [cutFactor,ite_eq_right h]
  by_cases e : bestCut i k
  · suffices f i * f k = f (i+k-2) by simp [this,e]
    rcases e with t | rfl | rfl
    · contradiction
    · rw [two,Int.one_mul,show 2+k-2=k by omega]
    · rw [two,Int.mul_one,show i+2-2=i by omega]
  unfold bestCut at *
  have lt := betterTwo (i+k) i hi (by omega) (by omega) (by omega) (by omega)
  unfold cost at lt
  rw [show i+k-i=k by omega,two,Int.one_mul] at lt
  omega

theorem cut_value (p i b k) (hi : 0 < i) (hk : 0 < k) (h : bestCut i k) :
    val (sandwich p i b k) = blockVal (sandwich p i b k) - 2*cutFactor (i+k)*f b := by
  have e := (cut_product i k hi hk).2.mpr h
  have hv := sandwich_counts p i b k
  rw [sandwich_val,blockVal,hv.2.2,triCost,← e]
  cases p <;> simp only [Bool.not_false,Bool.not_true] at hv <;> rw [hv.1,hv.2.1] <;> grind

def sameCounts (v w : List Bool) : Prop :=
  v.length = w.length ∧ v.count true = w.count true

/-- Maxima over all non-block words are exactly maxima over optimal cuts.
The empty class, for instance one copy of each letter, is allowed. -/
theorem fixed_second (w : List Bool) :
    (¬Sorted w ∧ ∀ v, sameCounts v w → ¬Sorted v → val v ≤ val w) ↔
    (cutWord w ∧ ∀ v, sameCounts v w → cutWord v → val v ≤ val w) := by
  have ns (v) (h : cutWord v) : ¬Sorted v := by
    obtain ⟨p,i,b,k,hi,hb,hk,_,rfl⟩ := h
    have lt := sandwich_lt p i b k hi hb hk
    intro hs
    have e : val (sandwich p i b k) = blockVal (sandwich p i b k) := (block_eq _).mpr hs
    omega
  constructor
  · rintro ⟨hs,hm⟩
    obtain ⟨v,hv,hl,ht,hu,_,he⟩ := compress w hs
    have := hm v ⟨hl,ht⟩ (ns v hv)
    exact ⟨(he (by omega)).symm ▸ hv,fun u e h => hm u e (ns u h)⟩
  · rintro ⟨hc,hm⟩
    refine ⟨ns _ hc,?_⟩
    intro v h hv
    obtain ⟨u,hu,hl,ht,hle,_⟩ := compress v hv
    exact Int.le_trans hle (hm u ⟨hl.trans h.1,ht.trans h.2⟩ hu)

theorem example_cuts :
    val (sandwich false 2 4 5) = 308 ∧ val (sandwich true 2 7 2) = 312 ∧
    (lifts 0 (skeleton 5 1) 0 1).length + (lifts 0 (skeleton 5 1).reverse 0 1).length +
    (lifts 0 [1,1,0,0,1,1] 0 0).length = 17 := by
  simp only [lifts_length]
  decide

end Signs
end

section -- Bridge

namespace Signs

theorem quota_deficit (l g t) (hn : 2 ≤ g.length) (hc : clean l g t) :
    let n := g.length
    let r := l+(g.sum+t)
    let w := bits g
    cost n (pick n r) ≤ cost n (w.count true) ∧
    peak (n+1) r - absDet (word l g t) =
      cost n (w.count true) - cost n (pick n r) + chargeSum 1 1 w := by
  dsimp only
  refine ⟨pick_min _ _ _ hn (available_clean _ _ _ hc).2,?_⟩
  have h := complement_count (bits g)
  rw [bits_size] at h
  have e : ∀ r, peak (g.length+1) r = top g.length r := by
    obtain ⟨x,hx⟩ : ∃ x, g.length = x+2 := ⟨g.length-2,by omega⟩
    rw [hx]; intro r; rfl
  rw [absDet_eq,clean_value _ _ _ hc,e,top,← exact_loss, Blocks.formula,
    show (bits g).count false + (bits g).count true = g.length by omega]
  unfold cost
  rw [show g.length - (bits g).count true = (bits g).count false by omega]
  omega

namespace Continuant

/-- A(t) v and the action of a run of unit entries. -/
def A (t : Int) (v : V) : V := (t*v.1+v.2,v.1)

def units : Nat → V → V
  | 0,v => v
  | m+1,v => addStep (units m v)

theorem collapse_two (v : V) :
    addStep (addStep v).swap = A 2 v := by
  simp [addStep,A,Prod.ext_iff]; omega

theorem collapse_three (v : V) :
    addStep (addStep (addStep v).swap).swap = A 3 v := by
  simp [addStep,A,Prod.ext_iff]; omega

private theorem commute (n : Nat) (v : V) :
    addStep (units n v) = units n (addStep v) := by
  induction n <;> simp_all [units]

private theorem run_p (i : Nat) (w : List Bool) :
    run (List.replicate i false ++ w) = units i (run w) := by
  induction i <;> simp_all [List.replicate_succ,units,addStep,run]

private theorem run_b (b : Nat) (w : List Bool) :
    run (List.replicate b true ++ w) = (units b (run w).swap).swap := by
  induction b <;> simp_all [List.replicate_succ,units,addStep,run,Int.add_comm]

private theorem entry (i b k : Nat) :
    val (sandwich false i b k) =
    (units i (addStep (units b (addStep (units k (1,0))).swap).swap)).1 := by
  have e : run [] = addStep (1,0) := rfl
  have h := run_p k []
  rw [List.append_nil,e,← commute] at h
  unfold val sandwich
  rw [List.append_assoc, run_p,Bool.not_false,run_b,h,← commute i]
  rfl

/-- The top left entries of P^i A(3) P^k and P^i A(2) P^b A(2) P^k. -/
theorem one_three (i k) : val (sandwich false i 1 k) =
    (units i (A 3 (units k (1,0)))).1 := by
  rw [entry,← collapse_three]; rfl

theorem two_twos (i b k) : val (sandwich false i (b+2) k) =
    (units i (A 2 (units b (A 2 (units k (1,0)))))).1 := by
  rw [entry,← collapse_two,← collapse_two, units,units,commute b]

/-- Merge consecutive unit factors across a change of letter. -/
def groups (u : Nat) (p : Bool) : List Bool → List Nat
  | [] => [u,1]
  | q :: w => if p = q then u :: groups 1 q w else groups (u+1) q w

def switches (p : Bool) : List Bool → Nat
  | [] => 0
  | q :: w => (if p = q then 0 else 1) + switches q w

def entries : List Bool → List Nat
  | [] => [1,1]
  | p :: w => 1 :: groups 1 p w

def changes : List Bool → Nat
  | [] => 0
  | p :: w => switches p w

def column : List Nat → V
  | [] => (1,0)
  | u :: l => A u (column l)

theorem join (u v : Int) (x : V) : A u (A v x).swap = A (u+v) x := by
  simp [A,Prod.ext_iff]
  grind

private theorem groups_action (w p u) : column (groups u p w) =
    A u (if p then (run w).swap else run w) := by
  induction w generalizing p u with
  | nil => cases p <;> simp [groups,column,run,A]
  | cons q w ih =>
    cases p <;> cases q <;> simp [groups,column,run,ih,A,Prod.ext_iff] <;> grind

private theorem groups_size (w p u) :
    (groups u p w).sum = u+w.length+1 ∧
    (groups u p w).length + switches p w = w.length+2 := by
  induction w generalizing p u with
  | nil => simp [groups,switches]
  | cons q w ih =>
    have a := ih q 1
    have b := ih q (u+1)
    by_cases h : p = q <;> simp only [groups,switches,h,↓reduceIte,
      List.sum_cons,List.length_cons] <;> constructor <;> omega

theorem switch_encoding (w : List Bool) :
    (column (entries w)).1 = val w ∧ (entries w).sum = w.length+2 ∧
    (entries w).sum - (entries w).length = changes w := by
  cases w with
  | nil => decide
  | cons p w =>
    have h := groups_size w p 1
    simp only [entries,changes,column,List.length_cons,List.sum_cons,groups_action]
    refine ⟨?_,by omega,by omega⟩
    cases p <;> simp [val,run,A] <;> omega

end Continuant

end Signs
end

section -- Window

namespace Signs

private theorem casStep (b t : Nat) :
    f (t+1) * f (b+t) - f t * f (b+t+1) = (-1:Int)^t * f b := by
  induction t with
  | zero => simp [f]
  | succ t ih =>
    rw [Nat.add_succ b t, Int.pow_succ,
        show f (t.succ+1) = f t + f (t+1) by rw [f],
        show f ((b+t).succ+1) = f (b+t) + f (b+t+1) by rw [f]]
    grind

theorem fib_difference (b t : Nat) : ∀ a : Nat,
    f (a+t) * f (b+t) - f t * f (a+b+t) = (-1:Int)^t * (f a * f b)
  | 0 => by simp [f]
  | 1 => by
    rw [Nat.add_comm 1 t,show 1+b+t=b+t+1 by omega,show f 1=1 by decide,Int.one_mul]
    exact casStep b t
  | a+2 => by
    have h := fib_difference b t a
    have e := fib_difference b t (a+1)
    rw [show a+1+t=a+t+1 by omega,show a+1+b+t=a+b+t+1 by omega] at e
    rw [show a+2+t=a+t+2 by omega,show a+2+b+t=a+b+t+2 by omega,
      show f (a+t+2)=f (a+t)+f (a+t+1) by rw [f],
      show f (a+b+t+2)=f (a+b+t)+f (a+b+t+1) by rw [f],
      show f (a+2) = f a+f (a+1) by rw [f]]
    grind

theorem even_cost {n j t : Nat} (he : t % 2 = 0) (hl : t < j) (hr : t < n-j) :
    cost n t < cost n j := by
  have h := fib_difference (n-j-t) t (j-t)
  have one : (-1:Int)^t = 1 := by
    calc
      _ = (-1:Int)^(2*(t/2)) := by rw [show 2*(t/2)=t by omega]
      _ = 1 := by rw [Int.pow_mul,show (-1:Int)^2=1 by decide,Int.one_pow]
  rw [show j-t+t=j by omega,show n-j-t+t=n-j by omega,
      show j-t+(n-j-t)+t=n-t by omega,one,Int.one_mul] at h
  have ha := f_pos (j-t-1)
  have hb := f_pos (n-j-t-1)
  rw [show j-t-1+1=j-t by omega] at ha
  rw [show n-j-t-1+1=n-j-t by omega] at hb
  have := Int.mul_pos ha hb
  unfold cost
  omega

def near (n j : Nat) : Prop := j ≤ 10 ∨ n-j ≤ 10

theorem two_better (n r j) (hj : ok n r j) (h : ¬near n j) :
    ∃ i k, ok n r i ∧ ok n r k ∧ k ≤ 10 ∧ cost n i < cost n k ∧ cost n k < cost n j := by
  unfold ok at hj
  unfold near at h
  obtain ⟨i,hi,hi',hi''⟩ : ∃ i : Nat, i ≤ 4 ∧ i%2 = 0 ∧ i%3 = r%3 :=
    ⟨if r%3 = 0 then 0 else if r%3 = 1 then 4 else 2, by split <;> (try split) <;> omega,
      by split <;> (try split) <;> omega, by split <;> (try split) <;> omega⟩
  exact ⟨i,i+6,by unfold ok; omega,by unfold ok; omega,by omega,
    even_cost hi' (by omega) (by omega),even_cost (by omega) (by omega) (by omega)⟩

theorem window_improves {n r w} (hn : 4 ≤ n) (hc : candidate n r w)
    (h : ¬near n (w.count true)) :
    ∃ v, candidate n r v ∧ near n (v.count true) ∧ val w < val v := by
  obtain ⟨i,k,hi,hk,hs,h1,h2⟩ := two_better _ _ _ hc.1.2 h
  have ht := pick_min _ _ _ (by omega) hi
  let v := List.replicate (n-k) false ++ List.replicate k true
  have hv : v.count true = k := by simp [v,List.count_replicate]
  have hl : v.length = n := by simp [v,Nat.sub_add_cancel hk.1]
  have hv' : Sorted v := .inl (by simp [v,List.count_replicate])
  have ev : val v = f (n+3) - cost n k := by
    rw [(block_eq v).mpr hv',hl,hv]
    simp [v,cost,List.count_replicate]
  have e := block_bound w
  have := complement_count w
  have len := hc.1.1
  rw [len, show w.count false = n-w.count true by omega] at e
  change val w ≤ f (n+3) - cost n (w.count true) at e
  refine ⟨v,⟨⟨hl,by rw [hv]; exact hk⟩,?_,.inl hv'⟩,.inl (by omega),by omega⟩
  unfold top; omega

theorem window_iff (n r w) (hn : 4 ≤ n) :
    bestCandidate n r w ↔ candidate n r w ∧ near n (w.count true) ∧
      ∀ v, candidate n r v → near n (v.count true) → val v ≤ val w := by
  constructor
  · rintro ⟨hc,hm⟩
    refine ⟨hc,?_,fun v hv _ => hm v hv⟩
    by_cases h : near n (w.count true)
    · exact h
    obtain ⟨v,hv,_,he⟩ := window_improves hn hc h
    have := hm v hv
    omega
  · rintro ⟨hc,_,hm⟩
    refine ⟨hc,?_⟩
    intro v hv
    by_cases h : near n (v.count true)
    · exact hm v hv h
    obtain ⟨u,hu,hs,he⟩ := window_improves hn hv h
    have := hm u hu hs
    omega

theorem sharp_window :
    top 20 10 = 25696 ∧ threshold 20 = 24476 ∧
    (∀ j : Fin 11, ok 20 10 j.val ↔ j.val = 1 ∨ j.val = 4 ∨ j.val = 7 ∨ j.val = 10) ∧
    f 23 - cost 20 1 = 24476 ∧ f 23 - cost 20 4 = 25696 ∧
    f 23 - cost 20 7 = 25628 ∧ f 23 - cost 20 10 = 25632 := by
  decide

theorem sharp_second (w) (hw : bestCandidate 20 10 w) :
    val w = 25632 ∧ w.count true = 10 ∧ w.count false = 10 := by
  obtain ⟨ht,hm,hj,h1,h4,h7,h10⟩ := sharp_window
  let v := List.replicate 10 false ++ List.replicate 10 true
  have hs : Sorted v := .inl (by simp [v])
  have ev : val v = 25632 := ((block_eq v).mpr hs).trans h10
  have hv : candidate 20 10 v :=
    ⟨⟨rfl, by unfold v; unfold ok; decide⟩,by omega,.inl hs⟩
  have lower := hw.2 v hv
  obtain ⟨⟨hl,hj'⟩,hu,_⟩ := hw.1
  have hs' : Sorted w := by
    rcases (matrix_band w (by omega)).mp (by rw [hl]; omega) with h | ⟨p,hp⟩
    · exact h
    · rw [hp, (sandwich_counts p 2 2 2).2.2] at hl
      omega
  have eq := (block_eq w).mpr hs'
  have := complement_count w
  rw [hl,show w.count false = 20-w.count true by omega] at eq
  change val w = f 23 - cost 20 (w.count true) at eq
  have hj'' := (hj ⟨w.count true, Nat.lt_succ_of_le hj'.2.1⟩).mp hj'
  change w.count true = 1 ∨ w.count true = 4 ∨ w.count true = 7 ∨ w.count true = 10 at hj''
  rcases hj'' with h|h|h|h <;> rw [h] at eq <;> omega

/-- One submaximal block suffices to keep the runner-up in the upper range.
In the exceptional case the given block already ties it. -/
theorem second_in_band {n r w v} (hn : 4 ≤ n) (hw : bestCandidate n r w)
    (hv : available n r v) (hs : Sorted v) (he : val v < top n r) :
    threshold n ≤ val w ∧
    (Sorted w ∨ (n = 6 ∧ val v = val w ∧ ∃ p, w = sandwich p 2 2 2)) := by
  have hl := hv.1
  have hl' := hw.1.1.1
  have low := block_level v (by omega) hs
  rw [hl] at low
  have cmp := hw.2 v ⟨hv,he,.inl hs⟩
  refine ⟨by omega,?_⟩
  rcases (matrix_band w (by omega)).mp (by rw [hl']; omega) with h | ⟨p,hp⟩
  · exact .inl h
  · rw [hp, (sandwich_counts p 2 2 2).2.2] at hl'
    have t : val w = threshold n := by
      rw [hp,sandwich_val,← hl']
      decide
    exact .inr ⟨by omega,by omega,p,hp⟩

theorem seventeen (w) :
    bestCandidate 6 4 w ↔
    w = [false,false,false,false,false,true] ∨ w = [true,false,false,false,false,false] ∨
    w = [true,true,false,false,true,true] := by
  let v := [false,false,false,false,false,true]
  have hvs : Sorted v := .inl rfl
  have hva : available 6 4 v := by unfold available ok v; decide
  have hv : val v = 29 := by decide
  have htop : top 6 4 = 31 := exceptional_tie.1
  have hbound (u) (hu : candidate 6 4 u) : val u ≤ 29 := by
    by_cases hh : 29 ≤ val u
    · have hl := hu.1.1
      have h := hu.1.2
      unfold ok at h
      have ht := hu.2.1
      rcases (matrix_band u (by omega)).mp
          (by rw [hl,exceptional_tie.2.1]; exact hh) with hs | ⟨p,hp⟩
      · have e := (block_eq u).mpr hs
        have := complement_count u
        have hj : u.count true = 1 ∨ u.count true = 4 := by omega
        rw [hl,show u.count false=6-u.count true by omega] at e
        rcases hj with hj|hj <;> rw [hj] at e
        · exact Int.le_of_eq (e.trans (by decide))
        · have : val u = 31 := e.trans (by decide)
          omega
      · rw [hp,sandwich_val]; decide
    · omega
  constructor
  · intro hw
    have he : val w = 29 := by
      have := hw.2 v ⟨hva,by omega,.inl hvs⟩
      have := hbound w hw.1
      omega
    have hl := hw.1.1.1
    have h := hw.1.1.2
    unfold ok at h
    rcases (second_in_band (by decide) hw hva hvs (by omega)).2 with hs | ⟨_,_,p,hp⟩
    · have e := (block_eq w).mpr hs
      have := complement_count w
      have hj : w.count true = 1 ∨ w.count true = 4 := by omega
      rw [hl,show w.count false=6-w.count true by omega] at e
      rcases hj with hj|hj
      · unfold Sorted at hs
        rw [hj,show w.count false = 5 by omega] at hs
        exact hs.elim Or.inl (fun eq => .inr (.inl eq))
      · rw [hj] at e
        have : val w = 31 := e.trans (by decide)
        omega
    · cases p
      · rw [hp] at h
        exact False.elim ((by decide : ¬ok 6 4 ((sandwich false 2 2 2).count true)) h)
      · exact .inr (.inr hp)
  · intro h
    suffices candidate 6 4 w ∧ val w = 29 from
      ⟨this.1,fun u hu => this.2.symm ▸ hbound u hu⟩
    rcases h with rfl | rfl | rfl
    · exact ⟨⟨hva,by decide,.inl hvs⟩,hv⟩
    · exact ⟨⟨by unfold available ok; decide,by decide,.inl (.inr rfl)⟩,by decide⟩
    · exact ⟨⟨by unfold available ok; decide,by decide,
        .inr ⟨by decide,true,2,2,2,by decide,by decide,by decide,.inr (.inl rfl),rfl⟩⟩,by decide⟩

end Signs
end

section -- Details

namespace Signs

theorem exact_rotations (x y : Int) :
    rot 1 (rot 1 (rot 1 (x,y))) = (-x,-y) ∧
    addStep (rot 1 (x,y)) = (y,x+y) ∧ addStep (rot 2 (x,y)) = (-x,y) ∧
    (rot 1 (x,y)).1 + (rot 1 (x,y)).2 = y ∧
    (rot 2 (x,y)).1 + (rot 2 (x,y)).2 = -x := by
  simp [rot, addStep] <;> omega

theorem initial_vectors :
    core [] 0 = (1,1) ∧ core [] 1 = (0,1) ∧ core [] 2 = (-1,0) := by
  decide

/-- The sign flips even for insertion in the middle of a gap. -/
theorem insert_three (u v : List Bool) :
    det ((u ++ pad 3 v).length+1) (tri (u ++ pad 3 v)) =
      -det ((u ++ v).length+1) (tri (u ++ v)) := by
  rw [determinant_eq, determinant_eq]
  suffices pair (u ++ pad 3 v) = flipV (pair (u ++ v)) by rw [this]; rfl
  induction u with
  | nil => simp [show 3 = (0+1)+1+1 by rfl, pair, flipV, Prod.ext_iff] <;> omega
  | cons p u ih => cases p <;> simp only [List.cons_append,pair,ih,flipV,Prod.ext_iff] <;> simp <;> omega

theorem residual_feasibility (l g t r) (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3) :
    (∃ a d c, a % 3 = l ∧ d.map (· % 3) = g ∧ c % 3 = t ∧
      (word a d c).count false = r) ↔ l+(g.sum+t) ≤ r ∧ (l+(g.sum+t))%3 = r%3 := by
  constructor
  · rintro ⟨a,d,c,ha,hd,hc,hr⟩
    have aux (v : List Nat) :
        (v.map (· % 3)).sum ≤ v.sum ∧ (v.map (· % 3)).sum % 3 = v.sum % 3 := by
      induction v with
      | nil => simp
      | cons b v ih => simp only [List.map_cons,List.sum_cons]; omega
    have h := aux d
    rw [hd] at h
    rw [word_minus] at hr
    omega
  · rintro ⟨ha,hb⟩
    refine ⟨r-(g.sum+t),g,t,by omega,?_,by omega,by rw [word_minus]; omega⟩
    have : g.map (· % 3) = g.map id := List.map_congr_left fun x hx => Nat.mod_eq_of_lt (hg x hx)
    simpa using this

theorem explicit_word (a b l : Nat) :
    word l (skeleton a b) 0 = List.replicate l false ++
    List.replicate (a+1) true ++ (List.replicate b [false,true]).flatten := by
  have e : spine (List.replicate b 1) 0 = true :: (List.replicate b [false,true]).flatten := by
    induction b with
    | zero => rfl
    | succ b ih => simp [List.replicate_succ,spine,ih]
  have h : spine (skeleton a b) 0 =
      List.replicate (a+1) true ++ (List.replicate b [false,true]).flatten := by
    induction a with
    | zero => simpa [skeleton] using e
    | succ a ih =>
      rw [show skeleton (a+1) b = 0 :: skeleton a b by simp [skeleton,List.replicate_succ]]
      rw [spine,pad_zero,ih,show List.replicate (a+1+1) true = true :: List.replicate (a+1) true by rw [List.replicate_succ]]; rfl
  rw [word,pad,h,List.append_assoc]

theorem cost_margin (n j : Nat) (hj : j ≤ n) :
    f (n+1)-cost n j = f (j+1)*f (n-j+1) ∧ cost n j = cost n (n-j) ∧
    (cost n j = 0 ↔ j = 0 ∨ j = n) := by
  have h := (Blocks.fibSum j (n-j)).1
  rw [Nat.add_sub_of_le hj] at h
  unfold cost
  rw [Nat.sub_sub_self hj]
  refine ⟨by omega,Int.mul_comm _ _,?_⟩
  by_cases he : j = 0 ∨ j = n
  · rcases he with he|he <;> simp [he,f]
  · have a := f_pos (j-1)
    have b := f_pos (n-j-1)
    rw [show j-1+1=j by omega] at a
    rw [show n-j-1+1=n-j by omega] at b
    have := Int.mul_pos a b
    omega

theorem end_costs (n : Nat) :
    (4 ≤ n → cost n 1-cost n 2 = f (n-3) ∧ 0 < f (n-3)) ∧
    (5 ≤ n → cost n 1-cost n 4 = 2*f (n-5)) ∧
    (7 ≤ n → cost n 3-cost n 4 = f (n-7)) ∧
    (n = 6 → cost n 3 = 4 ∧ cost n 4 = 3) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4,by omega⟩
    have := f_pos m
    change f 1 * f (m+3) - f 2 * f (m+2) = f (m+1) ∧ 0 < f (m+1)
    rw [show f (m+3) = f (m+1)+f (m+2) by rw [f]]
    simp [f] <;> omega
  · intro h
    obtain ⟨m,rfl⟩ : ∃ m, n = m+5 := ⟨n-5,by omega⟩
    change f 1 * f (m+4) - f 4 * f (m+1) = 2*f m
    simp [f]; omega
  · intro h
    obtain ⟨m,rfl⟩ : ∃ m, n = m+7 := ⟨n-7,by omega⟩
    change f 3 * f (m+4) - f 4 * f (m+3) = f m
    simp [f]; omega
  · rintro rfl; decide

theorem path_parity_counts (w : List Bool) :
    det (w.length+1) (tri w) =
      (((independentMasks w.length).filter (fun m => hits w m % 2 == 0)).length : Int) -
      ((independentMasks w.length).filter (fun m => hits w m % 2 == 1)).length := by
  have pow (k : Nat) : (-1 : Int)^k = if k%2 = 0 then 1 else -1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Int.pow_succ,ih]
      split <;> split <;> omega
  rw [determinant_path, pathSum]
  generalize independentMasks w.length = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons,List.sum_cons,pow,ih]
    by_cases h : hits w m % 2 = 0
    · simp [h]; omega
    · have he : hits w m % 2 = 1 := by omega
      simp [he]; omega

theorem original_maximizers (l : Nat) (g : List Nat) (t n r : Nat) (hn : 2 ≤ n) (hl : g.length = n)
    (hr : l+(g.sum+t) = r) :
    absDet (word l g t) = f (n+3) - cost n (pick n r) ↔
      clean l g t ∧ Sorted (bits g) ∧ ok n r ((bits g).count true) ∧
      ((bits g).count true = pick n r ∨ (bits g).count true = n-pick n r) := by
  subst n r
  rw [absDet_eq, ← show top g.length (l+(g.sum+t)) =
      f (g.length+3) - cost g.length (pick g.length (l+(g.sum+t))) from rfl, (large _ _ _ hn).2]
  exact ⟨fun h => ⟨h.1,h.2.1,(available_clean _ _ _ h.1).2,h.2.2⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.2⟩⟩

end Signs
end

section -- Census

namespace Signs
namespace Census

/-- Number of lifts of a reduced vector of weight s at quota (q,r). -/
def weight (q r s : Nat) : Nat :=
  if s ≤ r ∧ s % 3 = r % 3 then choose (q + (r-s)/3) q else 0

/-- All lists of m residues, for the internal gaps at low quotas. -/
def residues : Nat → List (List Nat)
  | 0 => [[]]
  | m+1 => (residues m).flatMap fun g => [0::g, 1::g, 2::g]

/-- At positive q ≤ 4 each endpoint has its own residue too. -/
def lowCount (q r : Nat) : Nat :=
  match lowSecond q r with
  | none => 0
  | some d =>
    ((residues (q-1)).map fun g =>
      ([0,1,2].map fun t =>
        ([0,1,2].map fun l =>
          if readV (rot l (core g t)) = d then weight q r (l + g.sum + t)
          else 0).sum).sum).sum

/-- The two best orientations for a given outer letter, including coincidences. -/
def cuts (p : Bool) (a b : Nat) : List (List Bool) :=
  if 2 ≤ a ∧ 0 < b then
    let i := if a = 2 then 1 else 2
    [sandwich p i b (a-i), sandwich p (a-i) b i]
  else []

/-- Deduplicate by matrix word before evaluating, retaining all ties in value. -/
def shapes (a b : Nat) : List (List Bool) :=
  let x := List.replicate a false
  let y := List.replicate b true
  ([x ++ y, y ++ x] ++ cuts false a b ++ cuts true b a).eraseDups

/-- Every admissible number of B letters contributes blocks and cuts. -/
def entries (q r : Nat) : List (Int × Nat) :=
  let n := q-1
  (List.range (min n r + 1)).flatMap fun j =>
    if ok n r j then
      (shapes (n-j) j).map fun w => (val w, weight q r j)
    else []

/-- Remove the highest level and sum all multiplicities at the next level. -/
def highCount (q r : Nat) : Nat :=
  let rows := entries q r
  let first : Int := rows.foldl (fun d row => max d row.1) (-1)
  let rest := rows.filter fun row => row.1 < first
  let second : Int := rest.foldl (fun d row => max d row.1) (-1)
  (rest.map fun row => if row.1 = second then row.2 else 0).sum

def count (q r : Nat) : Nat :=
  if r = 0 then 0 else if q ≤ 4 then lowCount q r else highCount q r

/-- Number of quotas, quotas with a second level, and words attaining it. -/
def totals (limit : Nat) : Nat × Nat × Nat :=
  let counts := (List.range (limit+1)).flatMap fun q =>
    (List.range (limit-q+1)).map (count q)
  (counts.length, (counts.filter (· > 0)).length, counts.sum)

end Census

theorem census_sizes :
    2^17 - 1 = (131071 : Nat) ∧ 2^21 - 1 = (2097151 : Nat) := by
  decide

theorem census_totals : Census.totals 20 = (231, 177, 12732) := by
  decide +kernel

end Signs
end
