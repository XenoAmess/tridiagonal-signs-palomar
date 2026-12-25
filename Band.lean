module

public import Cuts
public import Runs
public import Products

@[expose] public section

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
