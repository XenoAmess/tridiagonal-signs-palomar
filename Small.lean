module

public import Extremal

@[expose] public section

namespace Signs

/-- Lookup table for positive minus quota r, indexed by q and j = r mod 3. -/
def lowValue (q j : Nat) : Int :=
  match q with
  | 2 => if j = 2 then 0 else 1
  | 3 => if j = 1 then 2 else 3
  | 4 => if j = 0 then 4 else 5
  | _ => 0

/-- Second distinct magnitude for q ≤ 4. A singleton spectrum has no second value. -/
def lowSecond (q r : Nat) : Option Int :=
  if q = 0 ∨ 4 < q ∨ r = 0 ∨ (q = 1 ∧ r%3 ≠ 0) then none else some (lowValue q (r%3))

private theorem small_peak (q r : Nat) (hq : q ≤ 4) : peak q r = peak q (r%3) := by
  match q with
  | 0 | 1 | 2 => simp only [peak, Nat.mod_mod]
  | n+3 =>
    change top (n+2) r = top (n+2) (r%3)
    by_cases h : r%3 = 0
    · simp [top, pick, ok, h]
    · have e (j : Nat) : ok (n+2) r j ↔ ok (n+2) (r%3) j := by
        unfold ok
        omega
      simp only [top, pick, e]

/-- The inner gaps and final gap. The first gap absorbs the unused quota. -/
def sample (q j : Nat) : List Nat × Nat :=
  match q, j with
  | 1, _ => ([], 2)
  | 2, 0 => ([1], 2)
  | 2, 1 => ([0], 1)
  | 2, _ => ([2], 0)
  | 3, 0 => ([1,0], 2)
  | 3, 1 => ([0,0], 1)
  | 3, _ => ([0,0], 2)
  | 4, 0 => ([0,1,0], 2)
  | 4, 1 => ([0,1,0], 0)
  | _, _ => ([0,0,0], 2)

theorem sample_table :
    ∀ a : Fin 5, ∀ c : Fin 3,
    let q := a.val
    let j := c.val
    let s := if j = 0 then 3 else j
    let g := (sample q j).1
    let t := (sample q j).2
    0 < q → (q ≠ 1 ∨ j = 0) →
      g.length + 1 = q ∧ g.sum + t ≤ s ∧
      readV (rot (s - (g.sum+t)) (core g t)) = lowValue q j ∧
      peak q j = lowValue q j + (if q = 4 ∧ j = 0 then 4 else 2) := by
  decide

theorem sample_word (q r : Nat) (hq : q ≤ 4) (hp : 0 < q) (hr : 0 < r)
    (h : q ≠ 1 ∨ r%3 = 0) :
    (∃ w : List Bool, w.count true = q ∧ w.count false = r ∧ absDet w = lowValue q (r%3)) ∧
    peak q r = lowValue q (r%3) + (if q = 4 ∧ r%3 = 0 then 4 else 2) := by
  let g := (sample q (r%3)).1
  let t := (sample q (r%3)).2
  let s := if r%3 = 0 then 3 else r%3
  obtain ⟨ha,hb,hc,hd⟩ := sample_table ⟨q,by omega⟩ ⟨r%3,by omega⟩ hp h
  change g.sum + t ≤ s at hb
  change readV (rot (s-(g.sum+t)) (core g t)) = lowValue q (r%3) at hc
  have hs : s ≤ r ∧ s%3 = r%3 := by unfold s; split <;> omega
  have hmod : (s-(g.sum+t))%3 = (r-(g.sum+t))%3 := by omega
  refine ⟨⟨word (r-(g.sum+t)) g t, ?_, ?_, ?_⟩, ?_⟩
  · rw [word_plus]; exact ha
  · rw [word_minus]; omega
  · rw [absDet_eq,read_word]; simpa only [rot,hmod] using hc
  · rw [small_peak _ _ hq]; exact hd

private theorem pair_parity (w : List Bool) :
    (pair w).1%2 = f (w.length+1)%2 ∧ (pair w).2%2 = f (w.length+2)%2 := by
  induction w with
  | nil => decide
  | cons s w ih =>
    have he : f (w.length+1+2) = f (w.length+1) + f (w.length+2) := by rw [f]
    refine ⟨ih.2,?_⟩
    cases s <;> simp only [pair, List.length_cons, he, Bool.false_eq_true, ite_false, ite_true]
    · rw [Int.sub_emod, ih.1, ih.2, Int.add_emod]
      omega
    · rw [Int.add_comm, Int.add_emod, ih.1, ih.2, ← Int.add_emod]

theorem absDet_parity (w : List Bool) : absDet w % 2 = f (w.length+2) % 2 := by
  have := (pair_parity w).2
  rw [absDet_eq,mag]
  omega

private theorem same_parity (w : List Bool) (q r : Nat)
    (hp : w.count true = q) (hm : w.count false = r) :
    absDet w % 2 = peak q r % 2 := by
  obtain ⟨v,hv,hu,he⟩ := (main_result q r).1
  have hn : w.length = v.length := by
    have := complement_count w
    have := complement_count v
    omega
  rw [← he, absDet_parity, absDet_parity, hn]

private theorem four_loss (w : List Bool) (r : Nat) (hr : r%3 = 0)
    (hp : w.count true = 4) (hm : w.count false = r) (hl : absDet w < peak 4 r) :
    absDet w ≤ 4 := by
  have he : peak 4 r = 8 := by
    rw [small_peak _ _ (by decide),hr]; decide
  have ha := same_parity w 4 r hp hm
  rw [absDet_eq] at hl ha ⊢
  rcases decomp w with ⟨a,rfl⟩ | ⟨l,g,t,rfl⟩
  · simp at hp
  rw [word_plus] at hp
  rw [word_minus] at hm
  have hn : g.length = 3 := by omega
  by_cases hc : clean l g t
  · rw [clean_value l g t hc] at hl
    have hb := bits_count g hc.2.2
    have hu := hc.1
    have hv := hc.2.1
    have hn' : (bits g).length = 3 := (bits_size g).trans hn
    have hx := complement_count (bits g)
    have h : (bits g).count true = 3 ∨ (bits g).count false = 3 := by omega
    rcases h with h | h
    · have hrep := List.replicate_count_eq_of_count_eq_length (h.trans hn'.symm)
      rw [← hrep,h,he] at hl
      exact False.elim ((by decide : ¬ val (List.replicate 3 true) < 8) hl)
    · have hrep := List.replicate_count_eq_of_count_eq_length (h.trans hn'.symm)
      rw [← hrep,h,he] at hl
      exact False.elim ((by decide : ¬ val (List.replicate 3 false) < 8) hl)
  · have h := bad_bound l g t hc
    rw [hn, show f (3+2) = 5 by decide] at h
    omega

theorem small_second (q r : Nat) (hq : q ≤ 4) :
    match lowSecond q r with
    | none => ∀ w : List Bool, w.count true = q → w.count false = r → absDet w = peak q r
    | some d =>
      d < peak q r ∧
      (∃ w : List Bool, w.count true = q ∧ w.count false = r ∧ absDet w = d) ∧
      (∀ w : List Bool, w.count true = q → w.count false = r →
        absDet w < peak q r → absDet w ≤ d) := by
  unfold lowSecond
  by_cases h : q = 0 ∨ 4 < q ∨ r = 0 ∨ (q = 1 ∧ r%3 ≠ 0)
  · rw [ite_eq_left h]
    intro w hp hm
    obtain ⟨v,hv,hu,he⟩ := (main_result q r).1
    have hw := complement_count w
    have ht := complement_count v
    rcases h with h | h | h | ⟨rfl,h⟩
    · have ew := List.replicate_count_eq_of_count_eq_length
        (show w.count false = w.length by omega)
      have ev := List.replicate_count_eq_of_count_eq_length
        (show v.count false = v.length by omega)
      rw [hm] at ew
      rw [hu] at ev
      rw [← ew,ev,he]
    · omega
    · have ew := List.replicate_count_eq_of_count_eq_length
        (show w.count true = w.length by omega)
      have ev := List.replicate_count_eq_of_count_eq_length
        (show v.count true = v.length by omega)
      rw [hp] at ew
      rw [hv] at ev
      rw [← ew,ev,he]
    · have ha := same_parity w 1 r hp hm
      have hb := ((main_result 1 r).2 w hp hm).1
      have hc : 0 ≤ absDet w := by rw [absDet_eq,mag]; omega
      have hd : peak 1 r = 1 := by simp [peak,h]
      omega
  · rw [ite_eq_right h]
    obtain ⟨hw,hs⟩ := sample_word q r hq (by omega) (by omega) (by omega)
    refine ⟨by split at hs <;> omega,hw,?_⟩
    intro w hp hm hl
    split at hs
    next h =>
      obtain ⟨rfl,hr⟩ := h
      rw [hr]
      exact four_loss w r hr hp hm hl
    next =>
      have := same_parity w q r hp hm
      omega

theorem small_tie :
    lowSecond 4 2 = some 5 ∧
    clean 0 [1,0,1] 0 ∧ ¬clean 0 [0,0,0] 2 ∧
    absDet (word 0 [1,0,1] 0) = 5 ∧ absDet (word 0 [0,0,0] 2) = 5 := by
  simp [absDet_eq, clean, good]
  decide

end Signs
