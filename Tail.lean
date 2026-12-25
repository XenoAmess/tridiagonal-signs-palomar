module

public import Extremal

@[expose] public section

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
