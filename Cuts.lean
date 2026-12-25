module

public import Shape
public import Extremal

@[expose] public section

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
