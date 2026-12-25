module

public import Std

@[expose] public section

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
