module

public import Small
public import Window
public import Lifts

@[expose] public section

namespace Signs
namespace Census

/-- Number of lifts of a reduced vector of weight s at quota (q,r). -/
def weight (q r s : Nat) : Nat :=
  if s ≤ r ∧ s % 3 = r % 3 then choose (q + (r-s)/3) q else 0

/-- All lists of m residues, for the internal gaps at low quotas. -/
def residues : Nat → List (List Nat)
  | 0 => [[]]
  | m+1 => (residues m).flatMap fun g => [0::g, 1::g, 2::g]

/-- At positive q ≤ 4 each endpoint has its own residue too. -/
def lowCount (q r : Nat) : Nat :=
  match lowSecond q r with
  | none => 0
  | some d =>
    ((residues (q-1)).map fun g =>
      ([0,1,2].map fun t =>
        ([0,1,2].map fun l =>
          if readV (rot l (core g t)) = d then weight q r (l + g.sum + t)
          else 0).sum).sum).sum

/-- The two best orientations for a given outer letter, including coincidences. -/
def cuts (p : Bool) (a b : Nat) : List (List Bool) :=
  if 2 ≤ a ∧ 0 < b then
    let i := if a = 2 then 1 else 2
    [sandwich p i b (a-i), sandwich p (a-i) b i]
  else []

/-- Deduplicate by matrix word before evaluating, retaining all ties in value. -/
def shapes (a b : Nat) : List (List Bool) :=
  let x := List.replicate a false
  let y := List.replicate b true
  ([x ++ y, y ++ x] ++ cuts false a b ++ cuts true b a).eraseDups

/-- Every admissible number of B letters contributes blocks and cuts. -/
def entries (q r : Nat) : List (Int × Nat) :=
  let n := q-1
  (List.range (min n r + 1)).flatMap fun j =>
    if ok n r j then
      (shapes (n-j) j).map fun w => (val w, weight q r j)
    else []

/-- Remove the highest level and sum all multiplicities at the next level. -/
def highCount (q r : Nat) : Nat :=
  let rows := entries q r
  let first : Int := rows.foldl (fun d row => max d row.1) (-1)
  let rest := rows.filter fun row => row.1 < first
  let second : Int := rest.foldl (fun d row => max d row.1) (-1)
  (rest.map fun row => if row.1 = second then row.2 else 0).sum

def count (q r : Nat) : Nat :=
  if r = 0 then 0 else if q ≤ 4 then lowCount q r else highCount q r

/-- Number of quotas, quotas with a second level, and words attaining it. -/
def totals (limit : Nat) : Nat × Nat × Nat :=
  let counts := (List.range (limit+1)).flatMap fun q =>
    (List.range (limit-q+1)).map (count q)
  (counts.length, (counts.filter (· > 0)).length, counts.sum)

end Census

theorem census_sizes :
    2^17 - 1 = (131071 : Nat) ∧ 2^21 - 1 = (2097151 : Nat) := by
  decide

theorem census_totals : Census.totals 20 = (231, 177, 12732) := by
  decide +kernel

end Signs
