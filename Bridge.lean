module

public import Deficit
public import Runner

@[expose] public section

namespace Signs

theorem quota_deficit (l g t) (hn : 2 ≤ g.length) (hc : clean l g t) :
    let n := g.length
    let r := l+(g.sum+t)
    let w := bits g
    cost n (pick n r) ≤ cost n (w.count true) ∧
    peak (n+1) r - absDet (word l g t) =
      cost n (w.count true) - cost n (pick n r) + chargeSum 1 1 w := by
  dsimp only
  refine ⟨pick_min _ _ _ hn (available_clean _ _ _ hc).2,?_⟩
  have h := complement_count (bits g)
  rw [bits_size] at h
  have e : ∀ r, peak (g.length+1) r = top g.length r := by
    obtain ⟨x,hx⟩ : ∃ x, g.length = x+2 := ⟨g.length-2,by omega⟩
    rw [hx]; intro r; rfl
  rw [absDet_eq,clean_value _ _ _ hc,e,top,← exact_loss, Blocks.formula,
    show (bits g).count false + (bits g).count true = g.length by omega]
  unfold cost
  rw [show g.length - (bits g).count true = (bits g).count false by omega]
  omega

namespace Continuant

/-- A(t) v and the action of a run of unit entries. -/
def A (t : Int) (v : V) : V := (t*v.1+v.2,v.1)

def units : Nat → V → V
  | 0,v => v
  | m+1,v => addStep (units m v)

theorem collapse_two (v : V) :
    addStep (addStep v).swap = A 2 v := by
  simp [addStep,A,Prod.ext_iff]; omega

theorem collapse_three (v : V) :
    addStep (addStep (addStep v).swap).swap = A 3 v := by
  simp [addStep,A,Prod.ext_iff]; omega

private theorem commute (n : Nat) (v : V) :
    addStep (units n v) = units n (addStep v) := by
  induction n <;> simp_all [units]

private theorem run_p (i : Nat) (w : List Bool) :
    run (List.replicate i false ++ w) = units i (run w) := by
  induction i <;> simp_all [List.replicate_succ,units,addStep,run]

private theorem run_b (b : Nat) (w : List Bool) :
    run (List.replicate b true ++ w) = (units b (run w).swap).swap := by
  induction b <;> simp_all [List.replicate_succ,units,addStep,run,Int.add_comm]

private theorem entry (i b k : Nat) :
    val (sandwich false i b k) =
    (units i (addStep (units b (addStep (units k (1,0))).swap).swap)).1 := by
  have e : run [] = addStep (1,0) := rfl
  have h := run_p k []
  rw [List.append_nil,e,← commute] at h
  unfold val sandwich
  rw [List.append_assoc, run_p,Bool.not_false,run_b,h,← commute i]
  rfl

/-- The top left entries of P^i A(3) P^k and P^i A(2) P^b A(2) P^k. -/
theorem one_three (i k) : val (sandwich false i 1 k) =
    (units i (A 3 (units k (1,0)))).1 := by
  rw [entry,← collapse_three]; rfl

theorem two_twos (i b k) : val (sandwich false i (b+2) k) =
    (units i (A 2 (units b (A 2 (units k (1,0)))))).1 := by
  rw [entry,← collapse_two,← collapse_two, units,units,commute b]

/-- Merge consecutive unit factors across a change of letter. -/
def groups (u : Nat) (p : Bool) : List Bool → List Nat
  | [] => [u,1]
  | q :: w => if p = q then u :: groups 1 q w else groups (u+1) q w

def switches (p : Bool) : List Bool → Nat
  | [] => 0
  | q :: w => (if p = q then 0 else 1) + switches q w

def entries : List Bool → List Nat
  | [] => [1,1]
  | p :: w => 1 :: groups 1 p w

def changes : List Bool → Nat
  | [] => 0
  | p :: w => switches p w

def column : List Nat → V
  | [] => (1,0)
  | u :: l => A u (column l)

theorem join (u v : Int) (x : V) : A u (A v x).swap = A (u+v) x := by
  simp [A,Prod.ext_iff]
  grind

private theorem groups_action (w p u) : column (groups u p w) =
    A u (if p then (run w).swap else run w) := by
  induction w generalizing p u with
  | nil => cases p <;> simp [groups,column,run,A]
  | cons q w ih =>
    cases p <;> cases q <;> simp [groups,column,run,ih,A,Prod.ext_iff] <;> grind

private theorem groups_size (w p u) :
    (groups u p w).sum = u+w.length+1 ∧
    (groups u p w).length + switches p w = w.length+2 := by
  induction w generalizing p u with
  | nil => simp [groups,switches]
  | cons q w ih =>
    have a := ih q 1
    have b := ih q (u+1)
    by_cases h : p = q <;> simp only [groups,switches,h,↓reduceIte,
      List.sum_cons,List.length_cons] <;> constructor <;> omega

theorem switch_encoding (w : List Bool) :
    (column (entries w)).1 = val w ∧ (entries w).sum = w.length+2 ∧
    (entries w).sum - (entries w).length = changes w := by
  cases w with
  | nil => decide
  | cons p w =>
    have h := groups_size w p 1
    simp only [entries,changes,column,List.length_cons,List.sum_cons,groups_action]
    refine ⟨?_,by omega,by omega⟩
    cases p <;> simp [val,run,A] <;> omega

end Continuant

end Signs
