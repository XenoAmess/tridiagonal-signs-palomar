module

public import Models
public import Blocks

@[expose] public section

namespace Signs

def pad (k : Nat) (w : List Bool) := List.replicate k false ++ w

def spine : List Nat → Nat → List Bool
  | [], t => true :: pad t []
  | k :: g, t => true :: pad k (spine g t)

def word (l : Nat) (g : List Nat) (t : Nat) := pad l (spine g t)

@[simp] theorem pad_zero (w) : pad 0 w = w := rfl
@[simp] theorem pad_succ (k w) : pad (k+1) w = false :: pad k w := by
  simp [pad, List.replicate_succ]

@[simp] theorem pad_plus (k w) : (pad k w).count true = w.count true := by
  induction k <;> simp_all

@[simp] theorem pad_minus (k w) : (pad k w).count false = k + w.count false := by
  induction k <;> simp_all <;> omega

@[simp] theorem word_plus (l g t) : (word l g t).count true = g.length + 1 := by
  simp only [word, pad_plus]
  induction g <;> simp_all [spine]

@[simp] theorem word_minus (l g t) : (word l g t).count false = l + (g.sum + t) := by
  simp only [word, pad_minus]
  congr 1
  induction g <;> simp_all [spine, Nat.add_assoc]

theorem decomp (w : List Bool) :
    (∃ k, w = pad k []) ∨ ∃ l g t, w = word l g t := by
  induction w with
  | nil => exact .inl ⟨0, rfl⟩
  | cons s w ih =>
    rcases ih with ⟨k, rfl⟩ | ⟨l,g,t,rfl⟩ <;> cases s
    · exact .inl ⟨k+1, by simp⟩
    · exact .inr ⟨0, [], k, rfl⟩
    · exact .inr ⟨l+1,g,t,by simp [word]⟩
    · exact .inr ⟨0,l::g,t,rfl⟩

abbrev V := Int × Int

def coord (w : List Bool) : V := ((pair w).1, (pair w).2 - (pair w).1)
def rot (k : Nat) (v : V) : V :=
  if k % 3 = 0 then v else if k % 3 = 1 then (v.1+v.2, -v.1) else (v.2, -v.1-v.2)
def addStep (v : V) : V := (v.1+v.2, v.1)
def flipV (v : V) : V := (-v.1, -v.2)
def sameV (v u : V) : Prop := v = u ∨ v = flipV u

theorem coord_plus (w) : coord (true :: w) = addStep (coord w) := by
  simp [coord, pair, addStep]
  <;> omega

theorem coord_three (k w) : coord (pad (k+3) w) = flipV (coord (pad k w)) := by
  simp [pad_succ, coord, pair, flipV]
  <;> omega

theorem rotate (k w) : sameV (coord (pad k w)) (rot k (coord w)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 3
    · left
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [rot, coord, pair] <;> omega
    · obtain ⟨m, rfl⟩ : ∃ m, k = m+3 := ⟨k-3, by omega⟩
      rw [coord_three, show rot (m+3) = rot m by funext; simp [rot]]
      rcases ih m (by omega) with e | e
      · exact .inr (by rw [e])
      · left; rw [e]; simp [flipV]

theorem pad_same (k w v) (h : sameV (coord w) v) :
    sameV (coord (pad k w)) (rot k v) := by
  have hf : rot k (flipV v) = flipV (rot k v) := by
    unfold rot
    split <;> try split
    all_goals simp [flipV] <;> omega
  rcases h with e | e
  · rw [← e]; exact rotate k w
  · have r := rotate k w
    rw [e, hf] at r
    rcases r with a | a
    · exact .inr a
    · left; rw [a]; simp [flipV]

theorem plus_same (w v) (h : sameV (coord w) v) :
    sameV (coord (true :: w)) (addStep v) := by
  rw [coord_plus]
  rcases h with e | e
  · exact .inl (by rw [e])
  · right; rw [e]; simp [addStep, flipV] <;> omega

def core : List Nat → Nat → V
  | [], t => addStep (rot t (1,0))
  | k :: g, t => addStep (rot k (core g t))

theorem core_same (g t) : sameV (coord (spine g t)) (core g t) := by
  induction g with
  | nil => exact plus_same _ _ (pad_same t [] (1,0) (.inl rfl))
  | cons k g ih => exact plus_same _ _ (pad_same k _ _ ih)

def mag (w : List Bool) : Int := max (pair w).2 (-(pair w).2)
def readV (v : V) := max (v.1+v.2) (-(v.1+v.2))

theorem read_same (w v) (h : sameV (coord w) v) : mag w = readV v := by
  rcases h with h | h
  · rw [← h]; simp [readV, coord, mag]; omega
  · have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    simp only [coord,flipV] at a b
    unfold mag readV
    omega

theorem read_word (l g t) : mag (word l g t) = readV (rot l (core g t)) :=
  read_same _ _ (pad_same _ _ _ (core_same _ _))

theorem read_pad (k) : mag (pad k []) = readV (rot k (1,0)) :=
  read_same _ _ (rotate k [])


/-- After the first plus, the coordinate pair is controlled both in the
supremum norm and in the sum of absolute values. -/
def boxV (n : Nat) (v : V) : Prop :=
  -f (n+1) ≤ v.1 ∧ v.1 ≤ f (n+1) ∧ -f (n+1) ≤ v.2 ∧ v.2 ≤ f (n+1) ∧
  -f (n+2) ≤ v.1+v.2 ∧ v.1+v.2 ≤ f (n+2) ∧
  -f (n+2) ≤ v.1-v.2 ∧ v.1-v.2 ≤ f (n+2)

private theorem box_step (n k v) (h : boxV n v) :
    boxV (n+1) (addStep (rot k v)) := by
  have hf : f (n+1+2) = f (n+1) + f (n+2) := by rw [f]
  have hm : f (n+1) ≤ f (n+2) := by rw [show f (n+2) = f n + f (n+1) by rw [f]]; have := f_nonneg n; omega
  unfold boxV at *
  rw [show n+1+1 = n+2 by rfl]
  unfold rot
  split
  · simp only [addStep]; omega
  · split <;> simp only [addStep] <;> omega

theorem core_box (g t) : boxV (g.length + 1) (core g t) := by
  induction g with
  | nil => exact box_step 0 t (1,0) (by unfold boxV; decide)
  | cons k g ih => exact box_step _ _ _ ih

def good (g : List Nat) (t : Nat) := t % 3 = 0 ∧ ∀ k ∈ g, k % 3 ≠ 2
def bits (g : List Nat) : List Bool := g.map (fun k => decide (k % 3 = 1))

theorem core_loss (g t) (h : ¬good g t) : boxV g.length (core g t) := by
  induction g with
  | nil =>
    have h0 : t % 3 ≠ 0 := by simpa [good] using h
    simp only [core,rot, ite_eq_right h0]
    split <;> unfold boxV <;> decide
  | cons k g ih =>
    by_cases hk : k % 3 = 2
    · have hb := core_box g t
      simp only [List.length_cons, core, rot, ite_eq_right (show k % 3 ≠ 0 by omega),
        ite_eq_right (show k % 3 ≠ 1 by omega), addStep, boxV] at hb ⊢
      omega
    · exact box_step _ _ _ (ih (fun hg => h ⟨hg.1, by simpa [hk] using hg.2⟩))

theorem core_run (g t) (h : good g t) : core g t = run (bits g) := by
  induction g with
  | nil => simp [core, rot, h.1, addStep, bits, run]
  | cons k g ih =>
    have hk := h.2 k (by simp)
    have ih' := ih ⟨h.1, fun a ha => h.2 a (by simp [ha])⟩
    have : k % 3 = 0 ∨ k % 3 = 1 := by omega
    rcases this with e | e <;> simp [core, ih', rot, e, addStep, bits, run] <;> omega

theorem run_positive (w) : 0 < (run w).1 ∧ 0 < (run w).2 := by
  induction w with
  | nil => decide
  | cons a w ih => cases a <;> simp only [run] <;> omega

def clean (l : Nat) (g : List Nat) (t : Nat) := l % 3 = 0 ∧ good g t

theorem clean_value (l g t) (h : clean l g t) :
    mag (word l g t) = val (bits g) := by
  rw [read_word, core_run g t h.2]
  simp only [rot, h.1, ite_true, readV, val]
  have := run_positive (bits g)
  omega

theorem bad_bound (l g t) (h : ¬clean l g t) :
    mag (word l g t) ≤ f (g.length+2) := by
  rw [read_word]
  by_cases hl : l % 3 = 0
  · have hb := core_loss g t (fun hg => h ⟨hl,hg⟩)
    unfold boxV at hb
    simp only [rot, hl, ite_true, readV]
    omega
  · have hb := core_box g t
    unfold boxV at hb
    rw [show g.length+1+1 = g.length+2 by rfl] at hb
    simp only [rot, ite_eq_right hl]
    split <;> simp only [readV] <;> omega

theorem bits_size (g) : (bits g).length = g.length := by simp [bits]

theorem bits_count (g : List Nat) (h : ∀ k ∈ g, k % 3 ≠ 2) :
    (bits g).count true ≤ g.sum ∧ (bits g).count true % 3 = g.sum % 3 := by
  induction g with
  | nil => simp [bits]
  | cons k g ih =>
    have hk := h k (by simp)
    have he := ih (fun a ha => h a (by simp [ha]))
    have : k % 3 = 0 ∨ k % 3 = 1 := by omega
    unfold bits at *
    rcases this with e | e <;> simp [e] <;> omega

theorem complement_count (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => decide
  | cons a w ih => cases a <;> simp <;> omega

end Signs
