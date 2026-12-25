module

public import Blocks

@[expose] public section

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
