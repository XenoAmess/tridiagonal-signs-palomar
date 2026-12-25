module

public import Gaps
public import Quota

@[expose] public section

namespace Signs

def top (n r : Nat) : Int := f (n+3) - cost n (pick n r)
def peak : Nat → Nat → Int
  | 0, r => if r%3 = 1 then 0 else 1
  | 1, r => if r%3 = 0 then 2 else 1
  | 2, r => if r%3 = 2 then 2 else 3
  | n+3, r => top (n+2) r

def oneCase (i k : Nat) : Prop := (i+k)%3 ≠ 0 ∨ (i = 0 ∧ k = 0)
def twoCase (i j k : Nat) : Prop :=
  (i = 0 ∧ j ≤ 1 ∧ k = 0) ∨ (i,j,k) = (0,0,2) ∨ (i,j,k) = (0,1,1) ∨
  (i,j,k) = (1,1,0) ∨ (i,j,k) = (2,0,0)

def pattern (l : Nat) (g : List Nat) (t : Nat) : Prop :=
  let j := (bits g).count true
  let u := pick g.length (l + (g.sum + t))
  clean l g t ∧ Sorted (bits g) ∧ (j = u ∨ j = g.length - u)

def wins (l : Nat) (g : List Nat) (t : Nat) : Prop :=
  match g with
  | [] => oneCase (l%3) (t%3)
  | [k] => twoCase (l%3) (k%3) (t%3)
  | _ => pattern l g t

theorem no_plus (r) : mag (pad r []) = peak 0 r := by
  rw [read_pad]
  simp only [peak, rot]
  split <;> split <;> first | rfl | omega | (simp [readV]; omega)

private theorem one_table :
    ∀ i k : Fin 3,
    let y := readV (rot i.val (core [] k.val))
    let m := peak 1 (i.val + k.val)
    y ≤ m ∧ (y = m ↔ oneCase i.val k.val) := by
  unfold oneCase
  decide

private theorem two_table :
    ∀ i j k : Fin 3,
    let y := readV (rot i.val (core [j.val] k.val))
    let m := peak 2 (i.val + (j.val + k.val))
    y ≤ m ∧ (y = m ↔ twoCase i.val j.val k.val) := by
  unfold twoCase
  decide

theorem one_plus (l t : Nat) :
    mag (word l [] t) ≤ peak 1 (l+t) ∧
    (mag (word l [] t) = peak 1 (l+t) ↔ oneCase (l%3) (t%3)) := by
  rw [read_word]
  have e := one_table ⟨l%3,by omega⟩ ⟨t%3,by omega⟩
  have he : (l%3+t%3)%3 = (l+t)%3 := by omega
  simpa only [core, rot, Nat.mod_mod, peak, he] using e

theorem two_plus (l k t : Nat) :
    mag (word l [k] t) ≤ peak 2 (l+(k+t)) ∧
    (mag (word l [k] t) = peak 2 (l+(k+t)) ↔ twoCase (l%3) (k%3) (t%3)) := by
  rw [read_word]
  have e := two_table ⟨l%3,by omega⟩ ⟨k%3,by omega⟩ ⟨t%3,by omega⟩
  have he : (l%3+(k%3+t%3))%3 = (l+(k+t))%3 := by omega
  simpa only [core, rot, Nat.mod_mod, peak, he] using e


theorem strict_margin (n r : Nat) (hn : 2 ≤ n) : f (n+2) < top n r := by
  have h := cost_small n _ (pick_ok n r hn).1
  unfold top
  rw [show f (n+3) = f (n+1) + f (n+2) by rw [f]]
  omega

theorem large (l g t) (hn : 2 ≤ g.length) :
    mag (word l g t) ≤ top g.length (l+(g.sum+t)) ∧
    (mag (word l g t) = top g.length (l+(g.sum+t)) ↔ pattern l g t) := by
  by_cases hc : clean l g t
  · have a := bits_count g hc.2.2
    have b := complement_count (bits g)
    rw [bits_size] at b
    have hl := hc.1
    have ht := hc.2.1
    have hj : ok g.length (l+(g.sum+t)) ((bits g).count true) := by unfold ok; omega
    have hu := pick_min _ _ _ hn hj
    have he := pick_eq _ _ _ hn hj
    have hb := block_bound (bits g)
    have hs := block_eq (bits g)
    rw [bits_size, show (bits g).count false = g.length - (bits g).count true by omega] at hb hs
    rw [clean_value _ _ _ hc]
    unfold pattern top
    dsimp only
    rw [← he, ← hs]
    unfold cost at *
    exact ⟨by omega, fun e => ⟨hc, by omega, by omega⟩, fun e => by omega⟩
  · have ha := bad_bound _ _ _ hc
    have hb := strict_margin _ (l+(g.sum+t)) hn
    exact ⟨by omega, fun _ => by omega, fun e => False.elim (hc e.1)⟩

theorem all_gaps (l g t) :
    mag (word l g t) ≤ peak (g.length+1) (l+(g.sum+t)) ∧
    (mag (word l g t) = peak (g.length+1) (l+(g.sum+t)) ↔ wins l g t) := by
  match g with
  | [] => simpa [wins] using one_plus l t
  | [k] => simpa [wins] using two_plus l k t
  | a::b::g => exact large l (a::b::g) t (by simp)

def champion (w : List Bool) : Prop :=
  (∃ r, w = pad r []) ∨ ∃ l g t, w = word l g t ∧ wins l g t

theorem classification (w : List Bool) :
    mag w ≤ peak (w.count true) (w.count false) ∧
    (mag w = peak (w.count true) (w.count false) ↔ champion w) := by
  have h : mag w ≤ peak (w.count true) (w.count false) ∧
      (mag w = peak (w.count true) (w.count false) → champion w) := by
    rcases decomp w with ⟨r,rfl⟩ | ⟨l,g,t,rfl⟩
    · simp only [pad_plus, pad_minus, List.count_nil, Nat.add_zero, no_plus]
      exact ⟨Int.le_refl _, fun _ => .inl ⟨r, rfl⟩⟩
    · rw [word_plus, word_minus]
      have e := all_gaps l g t
      exact ⟨e.1, fun he => .inr ⟨l,g,t,rfl,e.2.mp he⟩⟩
  refine ⟨h.1,h.2,?_⟩
  rintro (⟨r,rfl⟩ | ⟨l,g,t,rfl,hw⟩)
  · simp [no_plus]
  · rw [word_plus, word_minus]
    exact (all_gaps l g t).2.mpr hw

def skeleton (a b : Nat) : List Nat := List.replicate a 0 ++ List.replicate b 1

private theorem skeleton_info (a b : Nat) :
    (skeleton a b).length = a+b ∧ (skeleton a b).sum = b ∧
    good (skeleton a b) 0 ∧ (bits (skeleton a b)).count true = b ∧
    Sorted (bits (skeleton a b)) := by
  have hg : good (skeleton a b) 0 := by
    refine ⟨rfl, ?_⟩
    intro k hk
    simp [skeleton] at hk
    rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  refine ⟨by simp [skeleton], ?_, hg, ?_, .inl ?_⟩
  · have hz : (List.replicate a 0 : List Nat).sum = 0 := by
      induction a <;> simp_all [List.replicate_succ]
    have ho : (List.replicate b 1 : List Nat).sum = b := by
      clear hg
      induction b <;> simp_all [List.replicate_succ, Nat.add_comm]
    simp [skeleton, hz, ho]
  · simp [skeleton, bits, List.count_replicate]
  · simp [skeleton, bits, List.count_replicate]

theorem witness_large (n r : Nat) (hn : 2 ≤ n) :
    let u := pick n r
    let w := word (r-u) (skeleton (n-u) u) 0
    w.count true = n+1 ∧ w.count false = r ∧ mag w = top n r := by
  let u := pick n r
  have hu : ok n r u := pick_ok n r hn
  unfold ok at hu
  have hh := skeleton_info (n-u) u
  have hl : (skeleton (n-u) u).length = n := by omega
  have hr : r-u+((skeleton (n-u) u).sum+0) = r := by omega
  have hp : pattern (r-u) (skeleton (n-u) u) 0 := by
    refine ⟨⟨by omega,hh.2.2.1⟩, hh.2.2.2.2, .inl ?_⟩
    rw [hl, hr]; exact hh.2.2.2.1
  have e := (large (r-u) (skeleton (n-u) u) 0 (by omega)).2.mpr hp
  rw [hl, hr] at e
  exact ⟨(word_plus _ _ _).trans (by rw [hl]), (word_minus _ _ _).trans hr, e⟩

theorem attainable (q r : Nat) :
    ∃ w : List Bool, w.count true = q ∧ w.count false = r ∧ mag w = peak q r := by
  match q with
  | 0 => exact ⟨pad r [],by simp,by simp,no_plus r⟩
  | 1 =>
    refine ⟨word r [] 0,by simp,by simp,?_⟩
    simpa using (one_plus r 0).2.mpr (by unfold oneCase; omega)
  | 2 =>
    let k := if r % 3 = 1 then 1 else 0
    have ha : k ≤ r := by unfold k; split <;> omega
    refine ⟨word (r-k) [k] 0,by simp,by simp; omega,?_⟩
    have hc : twoCase ((r-k)%3) (k%3) (0%3) := by
      unfold k
      split <;> simp [twoCase] <;> omega
    have e := (two_plus (r-k) k 0).2.mpr hc
    rw [show r-k+(k+0) = r by omega] at e
    exact e
  | n+3 => exact ⟨_, witness_large (n+2) r (by omega)⟩

def absDet (w : List Bool) : Int :=
  let d := det (w.length + 1) (tri w)
  max d (-d)

theorem absDet_eq (w) : absDet w = mag w := by
  simp [absDet, determinant_eq, mag]

theorem main_result (q r : Nat) :
    (∃ w : List Bool, w.count true = q ∧ w.count false = r ∧ absDet w = peak q r) ∧
    (∀ w : List Bool, w.count true = q → w.count false = r →
      absDet w ≤ peak q r ∧ (absDet w = peak q r ↔ champion w)) := by
  simp only [absDet_eq]
  exact ⟨attainable q r, by rintro w rfl rfl; exact classification w⟩

theorem path_result (q r : Nat) :
    (∃ w : List Bool, w.count true = q ∧ w.count false = r ∧
      max (pathSum w) (-(pathSum w)) = peak q r) ∧
    (∀ w : List Bool, w.count true = q → w.count false = r →
      max (pathSum w) (-(pathSum w)) ≤ peak q r ∧
      (max (pathSum w) (-(pathSum w)) = peak q r ↔ champion w)) := by
  simpa only [absDet, determinant_path] using main_result q r

end Signs

namespace Signs

theorem fibonacci_ceiling (q r : Nat) (hq : 1 ≤ q) :
    peak q r ≤ f (q+2) ∧
    (peak q r = f (q+2) ↔ r%3 = 0 ∨ (q-1 ≤ r ∧ r%3 = (q-1)%3)) := by
  match q with
  | 0 => omega
  | 1 => simp [peak, f]; split <;> omega
  | 2 => simp [peak, f]; split <;> omega
  | n+3 =>
    change top (n+2) r ≤ f (n+2+3) ∧
        (top (n+2) r = f (n+2+3) ↔ r%3 = 0 ∨ (n+2 ≤ r ∧ r%3 = (n+2)%3))
    have okp := pick_ok (n+2) r (by omega)
    have hlo := Int.mul_nonneg (f_nonneg (pick (n+2) r)) (f_nonneg (n+2-pick (n+2) r))
    unfold top cost
    refine ⟨by omega, ?_⟩
    by_cases h : r%3 = 0
    · have he : pick (n+2) r = 0 := by simp [pick,ok,h]
      rw [he]; simp [f,h]
    by_cases k : n+2 ≤ r ∧ r%3 = (n+2)%3
    · have he : pick (n+2) r = n+2 := by
        have he : ¬ok (n+2) r 0 := by unfold ok; omega
        have hi : ok (n+2) r (n+2) := by unfold ok; omega
        simp [pick,he,hi]
      rw [he]; simp [f,k]
    · have pos (i : Nat) (hi : 0 < i) : 0 < f i := by
        cases i with
        | zero => omega
        | succ i => exact f_pos i
      unfold ok at okp
      have he := Int.mul_pos (pos (pick (n+2) r) (by omega)) (pos (n+2-pick (n+2) r) (by omega))
      omega

theorem quota_example :
    pick 11 7 = 4 ∧ peak 12 7 = 338 ∧
    ∀ j : Nat, ok 11 7 j → (cost 11 (pick 11 7) = cost 11 j ↔ j = 4 ∨ j = 7) := by
  refine ⟨by decide,by decide,?_⟩
  intro j hj
  exact pick_eq 11 7 j (by decide) hj

end Signs
