module

public import Window
public import Fibres
public import Small

@[expose] public section

namespace Signs

theorem exact_rotations (x y : Int) :
    rot 1 (rot 1 (rot 1 (x,y))) = (-x,-y) ∧
    addStep (rot 1 (x,y)) = (y,x+y) ∧ addStep (rot 2 (x,y)) = (-x,y) ∧
    (rot 1 (x,y)).1 + (rot 1 (x,y)).2 = y ∧
    (rot 2 (x,y)).1 + (rot 2 (x,y)).2 = -x := by
  simp [rot, addStep] <;> omega

theorem initial_vectors :
    core [] 0 = (1,1) ∧ core [] 1 = (0,1) ∧ core [] 2 = (-1,0) := by
  decide

/-- The sign flips even for insertion in the middle of a gap. -/
theorem insert_three (u v : List Bool) :
    det ((u ++ pad 3 v).length+1) (tri (u ++ pad 3 v)) =
      -det ((u ++ v).length+1) (tri (u ++ v)) := by
  rw [determinant_eq, determinant_eq]
  suffices pair (u ++ pad 3 v) = flipV (pair (u ++ v)) by rw [this]; rfl
  induction u with
  | nil => simp [show 3 = (0+1)+1+1 by rfl, pair, flipV, Prod.ext_iff] <;> omega
  | cons p u ih => cases p <;> simp only [List.cons_append,pair,ih,flipV,Prod.ext_iff] <;> simp <;> omega

theorem residual_feasibility (l g t r) (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3) :
    (∃ a d c, a % 3 = l ∧ d.map (· % 3) = g ∧ c % 3 = t ∧
      (word a d c).count false = r) ↔ l+(g.sum+t) ≤ r ∧ (l+(g.sum+t))%3 = r%3 := by
  constructor
  · rintro ⟨a,d,c,ha,hd,hc,hr⟩
    have aux (v : List Nat) :
        (v.map (· % 3)).sum ≤ v.sum ∧ (v.map (· % 3)).sum % 3 = v.sum % 3 := by
      induction v with
      | nil => simp
      | cons b v ih => simp only [List.map_cons,List.sum_cons]; omega
    have h := aux d
    rw [hd] at h
    rw [word_minus] at hr
    omega
  · rintro ⟨ha,hb⟩
    refine ⟨r-(g.sum+t),g,t,by omega,?_,by omega,by rw [word_minus]; omega⟩
    have : g.map (· % 3) = g.map id := List.map_congr_left fun x hx => Nat.mod_eq_of_lt (hg x hx)
    simpa using this

theorem explicit_word (a b l : Nat) :
    word l (skeleton a b) 0 = List.replicate l false ++
    List.replicate (a+1) true ++ (List.replicate b [false,true]).flatten := by
  have e : spine (List.replicate b 1) 0 = true :: (List.replicate b [false,true]).flatten := by
    induction b with
    | zero => rfl
    | succ b ih => simp [List.replicate_succ,spine,ih]
  have h : spine (skeleton a b) 0 =
      List.replicate (a+1) true ++ (List.replicate b [false,true]).flatten := by
    induction a with
    | zero => simpa [skeleton] using e
    | succ a ih =>
      rw [show skeleton (a+1) b = 0 :: skeleton a b by simp [skeleton,List.replicate_succ]]
      rw [spine,pad_zero,ih,show List.replicate (a+1+1) true = true :: List.replicate (a+1) true by rw [List.replicate_succ]]; rfl
  rw [word,pad,h,List.append_assoc]

theorem cost_margin (n j : Nat) (hj : j ≤ n) :
    f (n+1)-cost n j = f (j+1)*f (n-j+1) ∧ cost n j = cost n (n-j) ∧
    (cost n j = 0 ↔ j = 0 ∨ j = n) := by
  have h := (Blocks.fibSum j (n-j)).1
  rw [Nat.add_sub_of_le hj] at h
  unfold cost
  rw [Nat.sub_sub_self hj]
  refine ⟨by omega,Int.mul_comm _ _,?_⟩
  by_cases he : j = 0 ∨ j = n
  · rcases he with he|he <;> simp [he,f]
  · have a := f_pos (j-1)
    have b := f_pos (n-j-1)
    rw [show j-1+1=j by omega] at a
    rw [show n-j-1+1=n-j by omega] at b
    have := Int.mul_pos a b
    omega

theorem end_costs (n : Nat) :
    (4 ≤ n → cost n 1-cost n 2 = f (n-3) ∧ 0 < f (n-3)) ∧
    (5 ≤ n → cost n 1-cost n 4 = 2*f (n-5)) ∧
    (7 ≤ n → cost n 3-cost n 4 = f (n-7)) ∧
    (n = 6 → cost n 3 = 4 ∧ cost n 4 = 3) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    obtain ⟨m,rfl⟩ : ∃ m, n = m+4 := ⟨n-4,by omega⟩
    have := f_pos m
    change f 1 * f (m+3) - f 2 * f (m+2) = f (m+1) ∧ 0 < f (m+1)
    rw [show f (m+3) = f (m+1)+f (m+2) by rw [f]]
    simp [f] <;> omega
  · intro h
    obtain ⟨m,rfl⟩ : ∃ m, n = m+5 := ⟨n-5,by omega⟩
    change f 1 * f (m+4) - f 4 * f (m+1) = 2*f m
    simp [f]; omega
  · intro h
    obtain ⟨m,rfl⟩ : ∃ m, n = m+7 := ⟨n-7,by omega⟩
    change f 3 * f (m+4) - f 4 * f (m+3) = f m
    simp [f]; omega
  · rintro rfl; decide

theorem path_parity_counts (w : List Bool) :
    det (w.length+1) (tri w) =
      (((independentMasks w.length).filter (fun m => hits w m % 2 == 0)).length : Int) -
      ((independentMasks w.length).filter (fun m => hits w m % 2 == 1)).length := by
  have pow (k : Nat) : (-1 : Int)^k = if k%2 = 0 then 1 else -1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Int.pow_succ,ih]
      split <;> split <;> omega
  rw [determinant_path, pathSum]
  generalize independentMasks w.length = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons,List.sum_cons,pow,ih]
    by_cases h : hits w m % 2 = 0
    · simp [h]; omega
    · have he : hits w m % 2 = 1 := by omega
      simp [he]; omega

theorem original_maximizers (l : Nat) (g : List Nat) (t n r : Nat) (hn : 2 ≤ n) (hl : g.length = n)
    (hr : l+(g.sum+t) = r) :
    absDet (word l g t) = f (n+3) - cost n (pick n r) ↔
      clean l g t ∧ Sorted (bits g) ∧ ok n r ((bits g).count true) ∧
      ((bits g).count true = pick n r ∨ (bits g).count true = n-pick n r) := by
  subst n r
  rw [absDet_eq, ← show top g.length (l+(g.sum+t)) =
      f (g.length+3) - cost g.length (pick g.length (l+(g.sum+t))) from rfl, (large _ _ _ hn).2]
  exact ⟨fun h => ⟨h.1,h.2.1,(available_clean _ _ _ h.1).2,h.2.2⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.2⟩⟩

end Signs
