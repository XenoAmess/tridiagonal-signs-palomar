module

public import Shape

@[expose] public section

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
