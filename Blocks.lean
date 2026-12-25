module

public import Fib

@[expose] public section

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
