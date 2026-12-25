module

public import Blocks

@[expose] public section

namespace Signs

/-- Left and right adjacent pairs obtained by successive Stern insertions. -/
def sternPair : List Bool → Int × Int
  | [] => (1,1)
  | false :: w => ((sternPair w).1, (sternPair w).1 + (sternPair w).2)
  | true :: w => ((sternPair w).1 + (sternPair w).2, (sternPair w).2)

/-- Exchange the choice of child whenever the current coordinates are swapped. -/
def translate : List Bool → List Bool
  | [] => []
  | b :: w => (if w.length % 2 = 0 then b else !b) :: translate w

@[simp] theorem translate_length (w) : (translate w).length = w.length := by
  induction w <;> simp_all [translate]

theorem translate_involution (w) : translate (translate w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases h : w.length % 2 = 0 <;> simp [translate, h, ih]

theorem stern_pair (w) : sternPair (translate w) =
    if w.length % 2 = 0 then run w else (run w).swap := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases h : w.length % 2 = 0
    · have e : (w.length+1) % 2 ≠ 0 := by omega
      cases b <;> simp [translate,sternPair,ih,h,e,run]
    · have e : (w.length+1) % 2 = 0 := by omega
      cases b <;> simp [translate,sternPair,ih,h,e,run] <;> omega

theorem stern_insertion (w) :
    (sternPair (translate w)).1 + (sternPair (translate w)).2 = val w := by
  rw [stern_pair]
  split <;> simp [val, Int.add_comm]

end Signs
