module

public import Band
public import Parity

@[expose] public section

namespace Signs

def cutWord (w : List Bool) : Prop :=
  ∃ p i b k, 0 < i ∧ 0 < b ∧ 0 < k ∧ bestCut i k ∧ w = sandwich p i b k

def blockVal (w : List Bool) : Int :=
  f (w.length+3) - f (w.count true) * f (w.count false)

theorem sandwich_lt (p i b k) (hi : 0 < i) (hb : 0 < b) (hk : 0 < k) :
    val (sandwich p i b k) < blockVal (sandwich p i b k) := by
  have pos (t : Nat) (ht : 0 < t) : 0 < f t := by
    cases t with
    | zero => omega
    | succ t => exact f_pos t
  have e := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2)
    (pos i hi)) (pos b hb)) (pos k hk)
  have h := sandwich_counts p i b k
  rw [sandwich_val, blockVal, h.2.2, triCost]
  cases p <;> simp only [Bool.not_false, Bool.not_true] at h <;> rw [h.1,h.2.1] <;>
    grind

theorem same_block (w v : List Bool) (hl : w.length = v.length)
    (ht : w.count true = v.count true) : blockVal w = blockVal v := by
  have := complement_count w
  have := complement_count v
  rw [blockVal,blockVal,hl,ht,show w.count false = v.count false by omega]

theorem compress (w : List Bool) (h : ¬Sorted w) :
    ∃ v, cutWord v ∧ v.length = w.length ∧ v.count true = w.count true ∧
      val w ≤ val v ∧ val v < blockVal v ∧ (val w = val v → w = v) := by
  obtain ⟨p,i,b,k,hi,hb,hk,hp,hb',hu,he⟩ := first_run w h
  have same (a c) (eq : a+c = i+k) :
      (sandwich p a b c).length = w.length ∧ (sandwich p a b c).count true = w.count true := by
    have hv := sandwich_counts p a b c
    have := complement_count w
    cases p <;> simp only [Bool.not_false,Bool.not_true] at * <;> constructor <;> omega
  by_cases hs : bestCut i k
  · have hv := same i k rfl
    exact ⟨_,⟨p,i,b,k,hi,hb,hk,hs,rfl⟩,hv.1,hv.2,hu,sandwich_lt p i b k hi hb hk,he⟩
  have lt := split_strict i b k hi hb hk hs
  unfold bestCut at hs
  have hv := same 2 (i+k-2) (by omega)
  have better : val w < val (sandwich p 2 b (i+k-2)) := by
    rw [sandwich_val] at hu
    rw [sandwich_val,show 2+b+(i+k-2)+3 = i+b+k+3 by omega]; omega
  exact ⟨_,⟨p,2,b,i+k-2,by omega,hb,by omega,.inr (.inl rfl),rfl⟩,
    hv.1,hv.2,by omega,sandwich_lt p 2 b _ (by omega) hb (by omega),by omega⟩

def candidate (n r : Nat) (w : List Bool) : Prop :=
  available n r w ∧ val w < top n r ∧
  (Sorted w ∨ (blockVal w = top n r ∧ cutWord w))

theorem block_top {n r w} (hn : 2 ≤ n) (h : available n r w) :
    blockVal w ≤ top n r := by
  have hcost := pick_min n r _ hn h.2
  have hl := h.1
  have := complement_count w
  unfold blockVal top
  rw [hl, show w.count false = n - w.count true by omega]
  unfold cost at *
  omega

theorem dominate {n r w} (hn : 2 ≤ n) (h : available n r w) (hv : val w < top n r) :
    ∃ v, candidate n r v ∧ val w ≤ val v ∧ (val w = val v → w = v) := by
  by_cases hs : Sorted w
  · exact ⟨w,⟨h,hv,.inl hs⟩,Int.le_refl _,fun _ => rfl⟩
  have hb := block_top hn h
  by_cases he : blockVal w = top n r
  · obtain ⟨v,hc,hl,ht,hu,hb',heq⟩ := compress w hs
    have ht' := (same_block v w hl ht).trans he
    exact ⟨v,⟨⟨hl.trans h.1,ht ▸ h.2⟩,by omega,.inr ⟨ht',hc⟩⟩,hu,heq⟩
  let v := List.replicate (w.count false) false ++ List.replicate (w.count true) true
  have hl : v.length = w.length := by simp [v]; have := complement_count w; omega
  have ht : v.count true = w.count true := by simp [v,List.count_replicate]
  have hsort : Sorted v := .inl (by simp [v,List.count_replicate])
  have eq : val v = blockVal w := ((block_eq v).mpr hsort).trans (same_block v w hl ht)
  have le : val w ≤ blockVal w := block_bound w
  have ne : val w ≠ blockVal w := fun e => hs ((block_eq w).mp e)
  exact ⟨v,⟨⟨hl.trans h.1, by rw [ht]; exact h.2⟩,by omega,.inl hsort⟩,by omega,by omega⟩

theorem candidate_floor {n r w} (hn : 4 ≤ n) (h : candidate n r w) : f (n+2) < val w := by
  have hl := h.1.1
  rcases h.2.2 with hs | ⟨_,p,i,b,k,hi,hb,hk,_,rfl⟩
  · have := block_level w (by omega) hs
    rw [hl] at this
    have := threshold_gt n (by omega)
    omega
  · rw [(sandwich_counts p i b k).2.2] at hl
    subst n
    have := tri_floor i b k hi hb hk hn
    rw [sandwich_val, show f (i+b+k+3) = f (i+b+k+1) + f (i+b+k+2) by rw [f]]
    omega

theorem candidate_exists (n r) (hn : 4 ≤ n) (hr : 0 < r) : ∃ w, candidate n r w := by
  obtain ⟨j,hj,hpos,hlt⟩ : ∃ j, ok n r j ∧ 0 < j ∧ j < n := by
    exact ⟨if r%3 = 0 then 3 else r%3, by unfold ok; split <;> omega,
      by split <;> omega, by split <;> omega⟩
  suffices ∃ w, available n r w ∧ val w < blockVal w by
    obtain ⟨w,hw,hv⟩ := this
    have := block_top (by omega) hw
    obtain ⟨v,hc,_⟩ := dominate (by omega) hw (by omega)
    exact ⟨v,hc⟩
  by_cases e : j = 1
  · subst j
    refine ⟨_,⟨?_,?_⟩, sandwich_lt false 1 1 (n-2) (by decide) (by decide) (by omega)⟩
    · simp [sandwich]; omega
    · simpa [sandwich,List.count_replicate] using hj
  · refine ⟨_,⟨?_,?_⟩, sandwich_lt true 1 (n-j) (j-1) (by decide) (by omega) (by omega)⟩
    · simp [sandwich]; omega
    · rw [(sandwich_counts true 1 (n-j) (j-1)).1,show 1+(j-1)=j by omega]; exact hj

def isSecond (q r : Nat) (w : List Bool) : Prop :=
  w.count true = q ∧ w.count false = r ∧ absDet w < peak q r ∧
  ∀ v : List Bool, v.count true = q → v.count false = r →
    absDet v < peak q r → absDet v ≤ absDet w

def bestCandidate (n r : Nat) (u : List Bool) : Prop :=
  candidate n r u ∧ ∀ v, candidate n r v → val v ≤ val u

private theorem peak_top (n r) (hn : 2 ≤ n) : peak (n+1) r = top n r := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  rfl

theorem below_dominated (n r w) (hn : 4 ≤ n) (hr : 0 < r)
    (hp : w.count true = n+1) (hm : w.count false = r) (hw : absDet w < top n r) :
    ∃ v, candidate n r v ∧ absDet w ≤ val v ∧
      (absDet w = val v → ∃ l g t, w = word l g t ∧ clean l g t ∧ bits g = v) := by
  rcases decomp w with ⟨a,rfl⟩ | ⟨l,g,t,rfl⟩
  · simp at hp
  rw [word_plus] at hp
  rw [word_minus] at hm
  have hl : g.length = n := by omega
  rw [absDet_eq] at hw ⊢
  by_cases hc : clean l g t
  · have e := available_clean l g t hc
    rw [hl,hm] at e
    rw [clean_value _ _ _ hc] at hw ⊢
    obtain ⟨v,hv,hs,he⟩ := dominate (by omega) e hw
    exact ⟨v,hv,hs,fun h => ⟨l,g,t,rfl,hc,he h⟩⟩
  · obtain ⟨v,hv⟩ := candidate_exists n r hn hr
    have := candidate_floor hn hv
    have hh := bad_bound _ _ _ hc
    rw [hl] at hh
    exact ⟨v,hv,by omega,by omega⟩

theorem second_iff (n r w) (hn : 4 ≤ n) (hr : 0 < r) :
    isSecond (n+1) r w ↔ w.count true = n+1 ∧ w.count false = r ∧
    ∃ l g t, w = word l g t ∧ clean l g t ∧ bestCandidate n r (bits g) := by
  unfold isSecond
  rw [peak_top n r (by omega)]
  constructor
  · rintro ⟨hp,hm,hw,hmax⟩
    have h : ∀ v, candidate n r v → val v ≤ absDet w := by
      intro v hv
      obtain ⟨u,hu,hu',eq⟩ := lift_available n r v hv.1
      rw [← eq]
      exact hmax u hu hu' (by rw [eq]; exact hv.2.1)
    obtain ⟨v,hv,hle,he⟩ := below_dominated n r w hn hr hp hm hw
    have hh := h v hv
    have eq : absDet w = val v := by omega
    obtain ⟨l,g,t,ew,hc,rfl⟩ := he eq
    rw [eq] at h
    exact ⟨hp,hm,l,g,t,ew,hc,hv,h⟩
  · rintro ⟨hp,hm,l,g,t,rfl,hc,hb⟩
    refine ⟨hp,hm,?_,?_⟩
    · rw [absDet_eq,clean_value _ _ _ hc]; exact hb.1.2.1
    · intro v hv hv' e
      obtain ⟨u,hu,hle,_⟩ := below_dominated n r v hn hr hv hv' e
      rw [absDet_eq (word l g t),clean_value _ _ _ hc]
      exact Int.le_trans hle (hb.2 u hu)

private theorem finite_max (P : List Bool → Prop) (s : List (List Bool))
    (h : ∃ u ∈ s, P u) : ∃ u ∈ s, P u ∧ ∀ v ∈ s, P v → val v ≤ val u := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    by_cases h' : ∃ u ∈ s, P u
    · obtain ⟨u,hu,hu',hb⟩ := ih h'
      by_cases e : P a ∧ val u < val a
      · refine ⟨a,by simp,e.1,?_⟩
        intro v hv hv'
        rcases List.mem_cons.mp hv with rfl | hvs
        · omega
        · have := hb v hvs hv'; omega
      · refine ⟨u,List.mem_cons_of_mem _ hu,hu',?_⟩
        intro v hv hv'
        rcases List.mem_cons.mp hv with rfl | hvs
        · exact Int.le_of_not_gt (fun e' => e ⟨hv',e'⟩)
        · exact hb v hvs hv'
    · obtain ⟨u,hu,hu'⟩ := h
      refine ⟨u,hu,hu',?_⟩
      intro v hv hv'
      have eq (w) (hw : w ∈ a::s) (hp : P w) : w = a :=
        (List.mem_cons.mp hw).resolve_right (fun hm => h' ⟨w,hm,hp⟩)
      rw [eq _ hu hu',eq _ hv hv']
      exact Int.le_refl _

theorem second_exists (n r) (hn : 4 ≤ n) (hr : 0 < r) :
    ∃ w, isSecond (n+1) r w := by
  obtain ⟨u,hu⟩ := candidate_exists n r hn hr
  obtain ⟨v,_,hv,hmax⟩ := finite_max (candidate n r) (masks n)
    ⟨u,(mem_masks u n).mpr hu.1.1,hu⟩
  obtain ⟨w,hp,hm,he⟩ := lift_available n r v hv.1
  refine ⟨w,hp,hm,?_,?_⟩
  · rw [he,peak_top _ _ (by omega)]; exact hv.2.1
  · intro x hx hx' h
    rw [peak_top _ _ (by omega)] at h
    obtain ⟨y,hy,hle,_⟩ := below_dominated n r x hn hr hx hx' h
    rw [he]
    exact Int.le_trans hle (hmax _ ((mem_masks y n).mpr hy.1.1) hy)

theorem no_second_zero (q w) : ¬isSecond q 0 w := by
  rintro ⟨hp,hm,hw,_⟩
  obtain ⟨u,hpu,hmu,he⟩ := attainable q 0
  have uniq (v : List Bool) (hv : v.count false = 0) : v = List.replicate (v.count true) true := by
    induction v with
    | nil => rfl
    | cons p v ih =>
      cases p with
      | false => simp at hv
      | true => simp at hv; simp [List.replicate_succ, ← ih hv]
  have eq : w = u := by
    exact (uniq w hm).trans (by rw [hp,← hpu]; exact (uniq u hmu).symm)
  rw [eq,absDet_eq,he] at hw
  omega

end Signs
