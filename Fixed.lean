module

public import Runner
public import Fibres

@[expose] public section

namespace Signs

def cutFactor (m : Nat) := if m = 2 then (1 : Int) else f (m-2)

theorem cut_product (i k : Nat) (hi : 0 < i) (hk : 0 < k) :
    cutFactor (i+k) ≤ f i * f k ∧ (f i * f k = cutFactor (i+k) ↔ bestCut i k) := by
  have two : f 2 = 1 := by decide
  by_cases h : i+k = 2
  · have : i = 1 := by omega
    have : k = 1 := by omega
    subst i k; unfold bestCut; decide
  rw [cutFactor,ite_eq_right h]
  by_cases e : bestCut i k
  · suffices f i * f k = f (i+k-2) by simp [this,e]
    rcases e with t | rfl | rfl
    · contradiction
    · rw [two,Int.one_mul,show 2+k-2=k by omega]
    · rw [two,Int.mul_one,show i+2-2=i by omega]
  unfold bestCut at *
  have lt := betterTwo (i+k) i hi (by omega) (by omega) (by omega) (by omega)
  unfold cost at lt
  rw [show i+k-i=k by omega,two,Int.one_mul] at lt
  omega

theorem cut_value (p i b k) (hi : 0 < i) (hk : 0 < k) (h : bestCut i k) :
    val (sandwich p i b k) = blockVal (sandwich p i b k) - 2*cutFactor (i+k)*f b := by
  have e := (cut_product i k hi hk).2.mpr h
  have hv := sandwich_counts p i b k
  rw [sandwich_val,blockVal,hv.2.2,triCost,← e]
  cases p <;> simp only [Bool.not_false,Bool.not_true] at hv <;> rw [hv.1,hv.2.1] <;> grind

def sameCounts (v w : List Bool) : Prop :=
  v.length = w.length ∧ v.count true = w.count true

/-- Maxima over all non-block words are exactly maxima over optimal cuts.
The empty class, for instance one copy of each letter, is allowed. -/
theorem fixed_second (w : List Bool) :
    (¬Sorted w ∧ ∀ v, sameCounts v w → ¬Sorted v → val v ≤ val w) ↔
    (cutWord w ∧ ∀ v, sameCounts v w → cutWord v → val v ≤ val w) := by
  have ns (v) (h : cutWord v) : ¬Sorted v := by
    obtain ⟨p,i,b,k,hi,hb,hk,_,rfl⟩ := h
    have lt := sandwich_lt p i b k hi hb hk
    intro hs
    have e : val (sandwich p i b k) = blockVal (sandwich p i b k) := (block_eq _).mpr hs
    omega
  constructor
  · rintro ⟨hs,hm⟩
    obtain ⟨v,hv,hl,ht,hu,_,he⟩ := compress w hs
    have := hm v ⟨hl,ht⟩ (ns v hv)
    exact ⟨(he (by omega)).symm ▸ hv,fun u e h => hm u e (ns u h)⟩
  · rintro ⟨hc,hm⟩
    refine ⟨ns _ hc,?_⟩
    intro v h hv
    obtain ⟨u,hu,hl,ht,hle,_⟩ := compress v hv
    exact Int.le_trans hle (hm u ⟨hl.trans h.1,ht.trans h.2⟩ hu)

theorem example_cuts :
    val (sandwich false 2 4 5) = 308 ∧ val (sandwich true 2 7 2) = 312 ∧
    (lifts 0 (skeleton 5 1) 0 1).length + (lifts 0 (skeleton 5 1).reverse 0 1).length +
    (lifts 0 [1,1,0,0,1,1] 0 0).length = 17 := by
  simp only [lifts_length]
  decide

end Signs
