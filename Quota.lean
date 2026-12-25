module

public import Fib

@[expose] public section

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
