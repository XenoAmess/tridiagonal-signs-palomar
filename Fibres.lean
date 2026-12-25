module

public import Lifts
public import Extremal

@[expose] public section

namespace Signs

theorem reduce_gaps (l g t) :
    mag (word l g t) = mag (word (l%3) (g.map (· % 3)) (t%3)) := by
  have h : core g t = core (g.map (· % 3)) (t%3) := by
    induction g with
    | nil => simp only [List.map_nil,core,rot,Nat.mod_mod]
    | cons k g ih => simp only [List.map_cons,core,rot,ih,Nat.mod_mod]
  simp only [read_word,rot,h,Nat.mod_mod]

theorem fibre_value (l g t m w) (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3)
    (hw : w ∈ lifts l g t m) :
    w.count true = g.length + 1 ∧ w.count false = l + (g.sum + t) + 3*m ∧
    absDet w = absDet (word l g t) := by
  obtain ⟨x,y,z,rfl,hx,hy,hz,hr⟩ := (mem_lifts _ _ _ _ _ hl hg ht).mp hw
  refine ⟨?_,hr,?_⟩
  · rw [word_plus, ← hy, List.length_map]
  · rw [absDet_eq, absDet_eq, reduce_gaps x y z, hx,hy,hz]


theorem fibre_extremal (l g t m) (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3) :
    (∀ w ∈ lifts l g t m, champion w) ↔
    absDet (word l g t) = peak (g.length+1) (l+(g.sum+t)+3*m) := by
  have eq (w) (hw : w ∈ lifts l g t m) :
      champion w ↔ absDet (word l g t) = peak (g.length+1) (l+(g.sum+t)+3*m) := by
    obtain ⟨a,b,c⟩ := fibre_value l g t m w hl hg ht hw
    rw [← (classification w).2, ← absDet_eq, a, b, c]
  constructor
  · intro h
    have hw : word (l+3*m) g t ∈ lifts l g t m := by
      refine (mem_lifts _ _ _ _ _ hl hg ht).mpr ⟨_,_,_,rfl,by omega,?_,by omega,?_⟩
      · have e : g.map (· % 3) = g.map id := by
          apply List.map_congr_left
          exact fun x hx => Nat.mod_eq_of_lt (hg x hx)
        simpa using e
      · rw [word_minus]; omega
    exact (eq _ hw).mp (h _ hw)
  · exact fun h w hw => (eq w hw).mpr h

/-- The four distinct reduced vectors of the worked example, grouped by j. -/
theorem example_size :
    (lifts 0 (skeleton 7 4) 0 1).length + (lifts 0 (skeleton 7 4).reverse 0 1).length +
    (lifts 0 (skeleton 4 7) 0 0).length + (lifts 0 (skeleton 4 7).reverse 0 0).length = 28 := by
  simp only [lifts_length]
  decide

theorem zero_fibre (r : Nat) :
    ([pad r []] : List (List Bool)).Nodup ∧
    ([pad r []] : List (List Bool)).length = choose (r/3) 0 ∧
    (∀ w : List Bool, w ∈ [pad r []] ↔
      w.count true = 0 ∧ w.count false = r ∧ absDet w = peak 0 r) := by
  refine ⟨by simp, by simp [choose], ?_⟩
  intro w
  rcases decomp w with ⟨k,rfl⟩ | ⟨l,g,t,rfl⟩
  · constructor
    · intro h
      rw [List.mem_singleton.mp h]
      simp [absDet_eq, no_plus]
    · intro h
      have e : k = r := by simpa using h.2.1
      simp [e]
  · have h : word l g t ≠ pad r [] := by
      intro e
      have := congrArg (List.count true) e
      simp at this
    simp [h]

end Signs
