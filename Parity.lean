module

public import Cuts

@[expose] public section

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
