module

public import Std

@[expose] public section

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
