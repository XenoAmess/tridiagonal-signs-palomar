module

public import Runner

@[expose] public section

namespace Signs

private theorem casStep (b t : Nat) :
    f (t+1) * f (b+t) - f t * f (b+t+1) = (-1:Int)^t * f b := by
  induction t with
  | zero => simp [f]
  | succ t ih =>
    rw [Nat.add_succ b t, Int.pow_succ,
        show f (t.succ+1) = f t + f (t+1) by rw [f],
        show f ((b+t).succ+1) = f (b+t) + f (b+t+1) by rw [f]]
    grind

theorem fib_difference (b t : Nat) : ∀ a : Nat,
    f (a+t) * f (b+t) - f t * f (a+b+t) = (-1:Int)^t * (f a * f b)
  | 0 => by simp [f]
  | 1 => by
    rw [Nat.add_comm 1 t,show 1+b+t=b+t+1 by omega,show f 1=1 by decide,Int.one_mul]
    exact casStep b t
  | a+2 => by
    have h := fib_difference b t a
    have e := fib_difference b t (a+1)
    rw [show a+1+t=a+t+1 by omega,show a+1+b+t=a+b+t+1 by omega] at e
    rw [show a+2+t=a+t+2 by omega,show a+2+b+t=a+b+t+2 by omega,
      show f (a+t+2)=f (a+t)+f (a+t+1) by rw [f],
      show f (a+b+t+2)=f (a+b+t)+f (a+b+t+1) by rw [f],
      show f (a+2) = f a+f (a+1) by rw [f]]
    grind

theorem even_cost {n j t : Nat} (he : t % 2 = 0) (hl : t < j) (hr : t < n-j) :
    cost n t < cost n j := by
  have h := fib_difference (n-j-t) t (j-t)
  have one : (-1:Int)^t = 1 := by
    calc
      _ = (-1:Int)^(2*(t/2)) := by rw [show 2*(t/2)=t by omega]
      _ = 1 := by rw [Int.pow_mul,show (-1:Int)^2=1 by decide,Int.one_pow]
  rw [show j-t+t=j by omega,show n-j-t+t=n-j by omega,
      show j-t+(n-j-t)+t=n-t by omega,one,Int.one_mul] at h
  have ha := f_pos (j-t-1)
  have hb := f_pos (n-j-t-1)
  rw [show j-t-1+1=j-t by omega] at ha
  rw [show n-j-t-1+1=n-j-t by omega] at hb
  have := Int.mul_pos ha hb
  unfold cost
  omega

def near (n j : Nat) : Prop := j ≤ 10 ∨ n-j ≤ 10

theorem two_better (n r j) (hj : ok n r j) (h : ¬near n j) :
    ∃ i k, ok n r i ∧ ok n r k ∧ k ≤ 10 ∧ cost n i < cost n k ∧ cost n k < cost n j := by
  unfold ok at hj
  unfold near at h
  obtain ⟨i,hi,hi',hi''⟩ : ∃ i : Nat, i ≤ 4 ∧ i%2 = 0 ∧ i%3 = r%3 :=
    ⟨if r%3 = 0 then 0 else if r%3 = 1 then 4 else 2, by split <;> (try split) <;> omega,
      by split <;> (try split) <;> omega, by split <;> (try split) <;> omega⟩
  exact ⟨i,i+6,by unfold ok; omega,by unfold ok; omega,by omega,
    even_cost hi' (by omega) (by omega),even_cost (by omega) (by omega) (by omega)⟩

theorem window_improves {n r w} (hn : 4 ≤ n) (hc : candidate n r w)
    (h : ¬near n (w.count true)) :
    ∃ v, candidate n r v ∧ near n (v.count true) ∧ val w < val v := by
  obtain ⟨i,k,hi,hk,hs,h1,h2⟩ := two_better _ _ _ hc.1.2 h
  have ht := pick_min _ _ _ (by omega) hi
  let v := List.replicate (n-k) false ++ List.replicate k true
  have hv : v.count true = k := by simp [v,List.count_replicate]
  have hl : v.length = n := by simp [v,Nat.sub_add_cancel hk.1]
  have hv' : Sorted v := .inl (by simp [v,List.count_replicate])
  have ev : val v = f (n+3) - cost n k := by
    rw [(block_eq v).mpr hv',hl,hv]
    simp [v,cost,List.count_replicate]
  have e := block_bound w
  have := complement_count w
  have len := hc.1.1
  rw [len, show w.count false = n-w.count true by omega] at e
  change val w ≤ f (n+3) - cost n (w.count true) at e
  refine ⟨v,⟨⟨hl,by rw [hv]; exact hk⟩,?_,.inl hv'⟩,.inl (by omega),by omega⟩
  unfold top; omega

theorem window_iff (n r w) (hn : 4 ≤ n) :
    bestCandidate n r w ↔ candidate n r w ∧ near n (w.count true) ∧
      ∀ v, candidate n r v → near n (v.count true) → val v ≤ val w := by
  constructor
  · rintro ⟨hc,hm⟩
    refine ⟨hc,?_,fun v hv _ => hm v hv⟩
    by_cases h : near n (w.count true)
    · exact h
    obtain ⟨v,hv,_,he⟩ := window_improves hn hc h
    have := hm v hv
    omega
  · rintro ⟨hc,_,hm⟩
    refine ⟨hc,?_⟩
    intro v hv
    by_cases h : near n (v.count true)
    · exact hm v hv h
    obtain ⟨u,hu,hs,he⟩ := window_improves hn hv h
    have := hm u hu hs
    omega

theorem sharp_window :
    top 20 10 = 25696 ∧ threshold 20 = 24476 ∧
    (∀ j : Fin 11, ok 20 10 j.val ↔ j.val = 1 ∨ j.val = 4 ∨ j.val = 7 ∨ j.val = 10) ∧
    f 23 - cost 20 1 = 24476 ∧ f 23 - cost 20 4 = 25696 ∧
    f 23 - cost 20 7 = 25628 ∧ f 23 - cost 20 10 = 25632 := by
  decide

theorem sharp_second (w) (hw : bestCandidate 20 10 w) :
    val w = 25632 ∧ w.count true = 10 ∧ w.count false = 10 := by
  obtain ⟨ht,hm,hj,h1,h4,h7,h10⟩ := sharp_window
  let v := List.replicate 10 false ++ List.replicate 10 true
  have hs : Sorted v := .inl (by simp [v])
  have ev : val v = 25632 := ((block_eq v).mpr hs).trans h10
  have hv : candidate 20 10 v :=
    ⟨⟨rfl, by unfold v; unfold ok; decide⟩,by omega,.inl hs⟩
  have lower := hw.2 v hv
  obtain ⟨⟨hl,hj'⟩,hu,_⟩ := hw.1
  have hs' : Sorted w := by
    rcases (matrix_band w (by omega)).mp (by rw [hl]; omega) with h | ⟨p,hp⟩
    · exact h
    · rw [hp, (sandwich_counts p 2 2 2).2.2] at hl
      omega
  have eq := (block_eq w).mpr hs'
  have := complement_count w
  rw [hl,show w.count false = 20-w.count true by omega] at eq
  change val w = f 23 - cost 20 (w.count true) at eq
  have hj'' := (hj ⟨w.count true, Nat.lt_succ_of_le hj'.2.1⟩).mp hj'
  change w.count true = 1 ∨ w.count true = 4 ∨ w.count true = 7 ∨ w.count true = 10 at hj''
  rcases hj'' with h|h|h|h <;> rw [h] at eq <;> omega

/-- One submaximal block suffices to keep the runner-up in the upper range.
In the exceptional case the given block already ties it. -/
theorem second_in_band {n r w v} (hn : 4 ≤ n) (hw : bestCandidate n r w)
    (hv : available n r v) (hs : Sorted v) (he : val v < top n r) :
    threshold n ≤ val w ∧
    (Sorted w ∨ (n = 6 ∧ val v = val w ∧ ∃ p, w = sandwich p 2 2 2)) := by
  have hl := hv.1
  have hl' := hw.1.1.1
  have low := block_level v (by omega) hs
  rw [hl] at low
  have cmp := hw.2 v ⟨hv,he,.inl hs⟩
  refine ⟨by omega,?_⟩
  rcases (matrix_band w (by omega)).mp (by rw [hl']; omega) with h | ⟨p,hp⟩
  · exact .inl h
  · rw [hp, (sandwich_counts p 2 2 2).2.2] at hl'
    have t : val w = threshold n := by
      rw [hp,sandwich_val,← hl']
      decide
    exact .inr ⟨by omega,by omega,p,hp⟩

theorem seventeen (w) :
    bestCandidate 6 4 w ↔
    w = [false,false,false,false,false,true] ∨ w = [true,false,false,false,false,false] ∨
    w = [true,true,false,false,true,true] := by
  let v := [false,false,false,false,false,true]
  have hvs : Sorted v := .inl rfl
  have hva : available 6 4 v := by unfold available ok v; decide
  have hv : val v = 29 := by decide
  have htop : top 6 4 = 31 := exceptional_tie.1
  have hbound (u) (hu : candidate 6 4 u) : val u ≤ 29 := by
    by_cases hh : 29 ≤ val u
    · have hl := hu.1.1
      have h := hu.1.2
      unfold ok at h
      have ht := hu.2.1
      rcases (matrix_band u (by omega)).mp
          (by rw [hl,exceptional_tie.2.1]; exact hh) with hs | ⟨p,hp⟩
      · have e := (block_eq u).mpr hs
        have := complement_count u
        have hj : u.count true = 1 ∨ u.count true = 4 := by omega
        rw [hl,show u.count false=6-u.count true by omega] at e
        rcases hj with hj|hj <;> rw [hj] at e
        · exact Int.le_of_eq (e.trans (by decide))
        · have : val u = 31 := e.trans (by decide)
          omega
      · rw [hp,sandwich_val]; decide
    · omega
  constructor
  · intro hw
    have he : val w = 29 := by
      have := hw.2 v ⟨hva,by omega,.inl hvs⟩
      have := hbound w hw.1
      omega
    have hl := hw.1.1.1
    have h := hw.1.1.2
    unfold ok at h
    rcases (second_in_band (by decide) hw hva hvs (by omega)).2 with hs | ⟨_,_,p,hp⟩
    · have e := (block_eq w).mpr hs
      have := complement_count w
      have hj : w.count true = 1 ∨ w.count true = 4 := by omega
      rw [hl,show w.count false=6-w.count true by omega] at e
      rcases hj with hj|hj
      · unfold Sorted at hs
        rw [hj,show w.count false = 5 by omega] at hs
        exact hs.elim Or.inl (fun eq => .inr (.inl eq))
      · rw [hj] at e
        have : val w = 31 := e.trans (by decide)
        omega
    · cases p
      · rw [hp] at h
        exact False.elim ((by decide : ¬ok 6 4 ((sandwich false 2 2 2).count true)) h)
      · exact .inr (.inr hp)
  · intro h
    suffices candidate 6 4 w ∧ val w = 29 from
      ⟨this.1,fun u hu => this.2.symm ▸ hbound u hu⟩
    rcases h with rfl | rfl | rfl
    · exact ⟨⟨hva,by decide,.inl hvs⟩,hv⟩
    · exact ⟨⟨by unfold available ok; decide,by decide,.inl (.inr rfl)⟩,by decide⟩
    · exact ⟨⟨by unfold available ok; decide,by decide,
        .inr ⟨by decide,true,2,2,2,by decide,by decide,by decide,.inr (.inl rfl),rfl⟩⟩,by decide⟩

end Signs
