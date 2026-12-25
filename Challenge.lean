module

public import Std

@[expose] public section
/- Each section follows the indicated v1 module. See README.md for the article map. -/
section -- Models
namespace Signs
def pair : List Bool → Int × Int
  | [] => (1, 1)
  | s :: w => ((pair w).2, if s then (pair w).2 + (pair w).1 else (pair w).2 - (pair w).1)
def eps (s : Bool) : Int := if s then 1 else -1
theorem pair_tail (w : List Bool) : (pair w).1 = (pair w.tail).2 := by sorry
theorem pair_cons_value (s : Bool) (w : List Bool) :
    (pair (s :: w)).2 = (pair w).2 + eps s * (pair w.tail).2 := by sorry
theorem pair_snoc_value (w : List Bool) (s : Bool) :
    (pair (w ++ [s])).2 = (pair w).2 + eps s * (pair w.dropLast).2 := by sorry
theorem pair_reverse_value (w : List Bool) : (pair w.reverse).2 = (pair w).2 := by sorry
abbrev Entries := Nat → Nat → Int
def cut (A : Entries) (j : Nat) : Entries :=
  fun i k => A (i + 1) (if k < j then k else k + 1)
def terms (f : Nat → Int) (start : Nat) : Nat → Int
  | 0 => 0
  | count + 1 => f start + terms f (start + 1) count
def det : Nat → Entries → Int
  | 0, _ => 1
  | n + 1, A => terms (fun j => (-1 : Int)^j * A 0 j * det n (cut A j)) 0 (n + 1)
def tri (w : List Bool) : Entries :=
  fun i j => if i = j ∨ i + 1 = j then 1
    else if i = j + 1 then -eps (w[j]?.getD true) else 0
theorem det_tri_cons (s : Bool) (w : List Bool) :
    det (w.length + 2) (tri (s :: w)) =
      det (w.length + 1) (tri w) + eps s * det w.length (tri w.tail) := by sorry
theorem determinant_eq (w : List Bool) : det (w.length + 1) (tri w) = (pair w).2 := by sorry
def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)
theorem mem_masks (m : List Bool) (n : Nat) : m ∈ masks n ↔ m.length = n := by sorry
theorem masks_nodup (n : Nat) : (masks n).Nodup := by sorry
def apart : List Bool → Bool
  | [] => true
  | true :: true :: _ => false
  | _ :: t => apart t
def independentMasks (n : Nat) := (masks n).filter apart
theorem mem_independentMasks (m : List Bool) (n : Nat) :
    m ∈ independentMasks n ↔ m.length = n ∧ apart m = true := by sorry
theorem independentMasks_nodup (n : Nat) : (independentMasks n).Nodup := by sorry
def hits : List Bool → List Bool → Nat
  | s :: w, b :: m => if b && !s then hits w m + 1 else hits w m
  | _, _ => 0
def pathSum (w : List Bool) : Int :=
  ((independentMasks w.length).map (fun m => (-1 : Int)^hits w m)).sum
theorem pathSum_cons (s : Bool) (w : List Bool) :
    pathSum (s :: w) = pathSum w + eps s * pathSum w.tail := by sorry
theorem pathSum_eq (w : List Bool) : pathSum w = (pair w).2 := by sorry
theorem determinant_path (w : List Bool) :
    det (w.length + 1) (tri w) = pathSum w := by sorry
end Signs
end
section -- Fib
namespace Signs
def f : Nat → Int
  | 0 => 0
  | 1 => 1
  | n+2 => f n + f (n+1)
theorem f_pos : ∀ n : Nat, 0 < f (n+1) := by sorry
theorem f_nonneg (n : Nat) : 0 ≤ f n := by sorry
end Signs
end
section -- Blocks
namespace Signs
def run : List Bool → Int × Int
  | [] => (1, 1)
  | false :: w => ((run w).1 + (run w).2, (run w).1)
  | true :: w => ((run w).2, (run w).1 + (run w).2)
def val (w : List Bool) : Int := (run w).1 + (run w).2
def Sorted (w : List Bool) : Prop :=
  w = List.replicate (w.count false) false ++ List.replicate (w.count true) true ∨
  w = List.replicate (w.count true) true ++ List.replicate (w.count false) false
namespace Blocks
def X (a b : Nat) : Int := f a * f (b+2) + f (a+1) * f (b+1)
def C (a b : Nat) : Int := f (a+1) * f (b+2) + f (a+2) * f (b+1)
theorem symmC (a b : Nat) : C a b = C b a := by sorry
theorem stepX (a b : Nat) : X (a+1) b = C a b := by sorry
theorem stepC (a b : Nat) : C (a+1) b = C a b + X a b := by sorry
theorem gap (a b : Nat) :
    X b (a+1) = X a b + 2 * (f (a+1) * f b) := by sorry
theorem fibSum (a b : Nat) :
    f (a+b+1) = f a * f b + f (a+1) * f (b+1) ∧
    f (a+b+2) = f (a+1) * f b + f (a+2) * f (b+1) := by sorry
theorem formula (a b : Nat) : C a b = f (a+b+3) - f b * f a := by sorry
end Blocks
open Blocks in
theorem block_bound (w : List Bool) :
    val w ≤ f (w.length + 3) - f (w.count true) * f (w.count false) := by sorry
open Blocks in
theorem block_eq (w : List Bool) :
    val w = f (w.length + 3) - f (w.count true) * f (w.count false) ↔ Sorted w := by sorry
open Blocks in
theorem joint_equality (w : List Bool) :
    (val w = C (w.count false) (w.count true) ∧ (run w).1 = X (w.count false) (w.count true) ↔
      w = List.replicate (w.count false) false ++ List.replicate (w.count true) true) ∧
    (val w = C (w.count false) (w.count true) ∧ (run w).2 = X (w.count true) (w.count false) ↔
      w = List.replicate (w.count true) true ++ List.replicate (w.count false) false) := by sorry
open Blocks in
theorem coord_bound (w : List Bool) :
    (run w).1 ≤ X (w.count false) (w.count true) ∧
    (run w).2 ≤ X (w.count true) (w.count false) := by sorry
namespace Blocks
end Blocks
open Blocks in
theorem weighted_left (w : List Bool) (α β : Int) (hβ : 0 < β) (hα : β < α) :
    α * (run w).1 + β * (run w).2 ≤
      β * C (w.count false) (w.count true) + (α-β) * X (w.count false) (w.count true) ∧
    (α * (run w).1 + β * (run w).2 =
      β * C (w.count false) (w.count true) + (α-β) * X (w.count false) (w.count true) ↔
      w = List.replicate (w.count false) false ++ List.replicate (w.count true) true) := by sorry
open Blocks in
theorem weighted_right (w : List Bool) (α β : Int) (hα : 0 < α) (hβ : α < β) :
    α * (run w).1 + β * (run w).2 ≤
      α * C (w.count false) (w.count true) + (β-α) * X (w.count true) (w.count false) ∧
    (α * (run w).1 + β * (run w).2 =
      α * C (w.count false) (w.count true) + (β-α) * X (w.count true) (w.count false) ↔
      w = List.replicate (w.count true) true ++ List.replicate (w.count false) false) := by sorry
end Signs
end
section -- Gaps
namespace Signs
def pad (k : Nat) (w : List Bool) := List.replicate k false ++ w
def spine : List Nat → Nat → List Bool
  | [], t => true :: pad t []
  | k :: g, t => true :: pad k (spine g t)
def word (l : Nat) (g : List Nat) (t : Nat) := pad l (spine g t)
theorem pad_zero (w) : pad 0 w = w := by sorry
theorem pad_succ (k w) : pad (k+1) w = false :: pad k w := by sorry
theorem pad_plus (k w) : (pad k w).count true = w.count true := by sorry
theorem pad_minus (k w) : (pad k w).count false = k + w.count false := by sorry
theorem word_plus (l g t) : (word l g t).count true = g.length + 1 := by sorry
theorem word_minus (l g t) : (word l g t).count false = l + (g.sum + t) := by sorry
theorem decomp (w : List Bool) :
    (∃ k, w = pad k []) ∨ ∃ l g t, w = word l g t := by sorry
abbrev V := Int × Int
def coord (w : List Bool) : V := ((pair w).1, (pair w).2 - (pair w).1)
def rot (k : Nat) (v : V) : V :=
  if k % 3 = 0 then v else if k % 3 = 1 then (v.1+v.2, -v.1) else (v.2, -v.1-v.2)
def addStep (v : V) : V := (v.1+v.2, v.1)
def flipV (v : V) : V := (-v.1, -v.2)
def sameV (v u : V) : Prop := v = u ∨ v = flipV u
theorem coord_plus (w) : coord (true :: w) = addStep (coord w) := by sorry
theorem coord_three (k w) : coord (pad (k+3) w) = flipV (coord (pad k w)) := by sorry
theorem rotate (k w) : sameV (coord (pad k w)) (rot k (coord w)) := by sorry
theorem pad_same (k w v) (h : sameV (coord w) v) :
    sameV (coord (pad k w)) (rot k v) := by sorry
theorem plus_same (w v) (h : sameV (coord w) v) :
    sameV (coord (true :: w)) (addStep v) := by sorry
def core : List Nat → Nat → V
  | [], t => addStep (rot t (1,0))
  | k :: g, t => addStep (rot k (core g t))
theorem core_same (g t) : sameV (coord (spine g t)) (core g t) := by sorry
def mag (w : List Bool) : Int := max (pair w).2 (-(pair w).2)
def readV (v : V) := max (v.1+v.2) (-(v.1+v.2))
theorem read_same (w v) (h : sameV (coord w) v) : mag w = readV v := by sorry
theorem read_word (l g t) : mag (word l g t) = readV (rot l (core g t)) := by sorry
theorem read_pad (k) : mag (pad k []) = readV (rot k (1,0)) := by sorry
def boxV (n : Nat) (v : V) : Prop :=
  -f (n+1) ≤ v.1 ∧ v.1 ≤ f (n+1) ∧ -f (n+1) ≤ v.2 ∧ v.2 ≤ f (n+1) ∧
  -f (n+2) ≤ v.1+v.2 ∧ v.1+v.2 ≤ f (n+2) ∧
  -f (n+2) ≤ v.1-v.2 ∧ v.1-v.2 ≤ f (n+2)
theorem core_box (g t) : boxV (g.length + 1) (core g t) := by sorry
def good (g : List Nat) (t : Nat) := t % 3 = 0 ∧ ∀ k ∈ g, k % 3 ≠ 2
def bits (g : List Nat) : List Bool := g.map (fun k => decide (k % 3 = 1))
theorem core_loss (g t) (h : ¬good g t) : boxV g.length (core g t) := by sorry
theorem core_run (g t) (h : good g t) : core g t = run (bits g) := by sorry
theorem run_positive (w) : 0 < (run w).1 ∧ 0 < (run w).2 := by sorry
def clean (l : Nat) (g : List Nat) (t : Nat) := l % 3 = 0 ∧ good g t
theorem clean_value (l g t) (h : clean l g t) :
    mag (word l g t) = val (bits g) := by sorry
theorem bad_bound (l g t) (h : ¬clean l g t) :
    mag (word l g t) ≤ f (g.length+2) := by sorry
theorem bits_size (g) : (bits g).length = g.length := by sorry
theorem bits_count (g : List Nat) (h : ∀ k ∈ g, k % 3 ≠ 2) :
    (bits g).count true ≤ g.sum ∧ (bits g).count true % 3 = g.sum % 3 := by sorry
theorem complement_count (w : List Bool) : w.count true + w.count false = w.length := by sorry
end Signs
end
section -- Quota
namespace Signs
def ok (n r j : Nat) : Prop := j ≤ n ∧ j ≤ r ∧ j % 3 = r % 3
instance (n r j : Nat) : Decidable (ok n r j) := by
  unfold ok
  infer_instance
def pick (n r : Nat) : Nat :=
  if ok n r 0 then 0
  else if ok n r n then n
  else if ok n r 2 then 2
  else if ok n r (n-2) then n-2
  else if ok n r 4 then 4
  else 1
def cost (n j : Nat) : Int := f j * f (n-j)
theorem pick_ok (n r : Nat) (hn : 2 ≤ n) : ok n r (pick n r) := by sorry
theorem cost_small (n j : Nat) (hj : j ≤ n) : cost n j < f (n+1) := by sorry
theorem betterTwo (n j : Nat) (ha : 0 < j) (hb : j < n)
    (hc : j ≠ 2) (hd : j ≠ n-2) (hn : 3 ≤ n) :
    cost n 2 < cost n j := by sorry
theorem pick_min (n r j : Nat) (hn : 2 ≤ n) (hj : ok n r j) :
    cost n (pick n r) ≤ cost n j := by sorry
theorem pick_eq (n r j : Nat) (hn : 2 ≤ n) (hj : ok n r j) :
    cost n (pick n r) = cost n j ↔ j = pick n r ∨ j = n - pick n r := by sorry
end Signs
end
section -- Extremal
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
theorem no_plus (r) : mag (pad r []) = peak 0 r := by sorry
theorem one_plus (l t : Nat) :
    mag (word l [] t) ≤ peak 1 (l+t) ∧
    (mag (word l [] t) = peak 1 (l+t) ↔ oneCase (l%3) (t%3)) := by sorry
theorem two_plus (l k t : Nat) :
    mag (word l [k] t) ≤ peak 2 (l+(k+t)) ∧
    (mag (word l [k] t) = peak 2 (l+(k+t)) ↔ twoCase (l%3) (k%3) (t%3)) := by sorry
theorem strict_margin (n r : Nat) (hn : 2 ≤ n) : f (n+2) < top n r := by sorry
theorem large (l g t) (hn : 2 ≤ g.length) :
    mag (word l g t) ≤ top g.length (l+(g.sum+t)) ∧
    (mag (word l g t) = top g.length (l+(g.sum+t)) ↔ pattern l g t) := by sorry
theorem all_gaps (l g t) :
    mag (word l g t) ≤ peak (g.length+1) (l+(g.sum+t)) ∧
    (mag (word l g t) = peak (g.length+1) (l+(g.sum+t)) ↔ wins l g t) := by sorry
def champion (w : List Bool) : Prop :=
  (∃ r, w = pad r []) ∨ ∃ l g t, w = word l g t ∧ wins l g t
theorem classification (w : List Bool) :
    mag w ≤ peak (w.count true) (w.count false) ∧
    (mag w = peak (w.count true) (w.count false) ↔ champion w) := by sorry
def skeleton (a b : Nat) : List Nat := List.replicate a 0 ++ List.replicate b 1
theorem witness_large (n r : Nat) (hn : 2 ≤ n) :
    let u := pick n r
    let w := word (r-u) (skeleton (n-u) u) 0
    w.count true = n+1 ∧ w.count false = r ∧ mag w = top n r := by sorry
theorem attainable (q r : Nat) :
    ∃ w : List Bool, w.count true = q ∧ w.count false = r ∧ mag w = peak q r := by sorry
def absDet (w : List Bool) : Int :=
  let d := det (w.length + 1) (tri w)
  max d (-d)
theorem absDet_eq (w) : absDet w = mag w := by sorry
theorem main_result (q r : Nat) :
    (∃ w : List Bool, w.count true = q ∧ w.count false = r ∧ absDet w = peak q r) ∧
    (∀ w : List Bool, w.count true = q → w.count false = r →
      absDet w ≤ peak q r ∧ (absDet w = peak q r ↔ champion w)) := by sorry
theorem path_result (q r : Nat) :
    (∃ w : List Bool, w.count true = q ∧ w.count false = r ∧
      max (pathSum w) (-(pathSum w)) = peak q r) ∧
    (∀ w : List Bool, w.count true = q → w.count false = r →
      max (pathSum w) (-(pathSum w)) ≤ peak q r ∧
      (max (pathSum w) (-(pathSum w)) = peak q r ↔ champion w)) := by sorry
end Signs
namespace Signs
theorem fibonacci_ceiling (q r : Nat) (hq : 1 ≤ q) :
    peak q r ≤ f (q+2) ∧
    (peak q r = f (q+2) ↔ r%3 = 0 ∨ (q-1 ≤ r ∧ r%3 = (q-1)%3)) := by sorry
theorem quota_example :
    pick 11 7 = 4 ∧ peak 12 7 = 338 ∧
    ∀ j : Nat, ok 11 7 j → (cost 11 (pick 11 7) = cost 11 j ↔ j = 4 ∨ j = 7) := by sorry
end Signs
end
section -- Lifts
namespace Signs
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)
namespace Lifts
abbrev Gaps := Nat × List Nat
def encode (a : Nat) : List Nat → List Bool
  | [] => pad a []
  | b::g => pad a (true :: encode b g)
def decode : List Bool → Gaps
  | [] => (0, [])
  | false :: w => ((decode w).1 + 1, (decode w).2)
  | true :: w => (0, (decode w).1 :: (decode w).2)
theorem left_inverse (a g) : decode (encode a g) = (a,g) := by sorry
theorem encode_word (l g t) : encode l (g ++ [t]) = word l g t := by sorry
def consGap (a : Nat) (v : Gaps) : Gaps := (a, v.1 :: v.2)
def triple (v : Gaps) : Gaps := (v.1+3, v.2)
def fill : Nat → List Nat → Nat → List Gaps
  | a, [], m => [(a+3*m, [])]
  | a, b::g, 0 => (fill b g 0).map (consGap a)
  | a, b::g, m+1 => (fill b g (m+1)).map (consGap a) ++ (fill a (b::g) m).map triple
termination_by _ g m => g.length + m
decreasing_by all_goals simp <;> omega
theorem size (a g m) : (fill a g m).length = choose (m+g.length) g.length := by sorry
theorem mem_fill (a g m k w) (ha : a < 3) (hg : ∀ b ∈ g, b < 3) :
    (k,w) ∈ fill a g m ↔
    k % 3 = a ∧ w.map (· % 3) = g ∧ k + w.sum = a + g.sum + 3*m := by sorry
theorem no_repetition (a g m) : (fill a g m).Nodup := by sorry
end Lifts
open Lifts
theorem word_injective {l g t l' g' t'} (h : word l g t = word l' g' t') :
    l = l' ∧ g = g' ∧ t = t' := by sorry
def lifts (l : Nat) (g : List Nat) (t m : Nat) : List (List Bool) :=
  (fill l (g ++ [t]) m).map (fun v => encode v.1 v.2)
theorem lifts_length (l g t m) :
    (lifts l g t m).length = choose (m + (g.length+1)) (g.length+1) := by sorry
theorem lifts_nodup (l g t m) : (lifts l g t m).Nodup := by sorry
theorem mem_lifts (l g t m w) (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3) :
    w ∈ lifts l g t m ↔ ∃ l' g' t', w = word l' g' t' ∧ l' % 3 = l ∧
      g'.map (· % 3) = g ∧ t' % 3 = t ∧ w.count false = l + (g.sum + t) + 3*m := by sorry
theorem lifts_unique {l g t m l' g' t' m' w}
    (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3)
    (hl' : l' < 3) (hg' : ∀ b ∈ g', b < 3) (ht' : t' < 3)
    (hw : w ∈ lifts l g t m) (hw' : w ∈ lifts l' g' t' m') :
    l = l' ∧ g = g' ∧ t = t' ∧ m = m' := by sorry
end Signs
end
section -- Fibres
namespace Signs
theorem reduce_gaps (l g t) :
    mag (word l g t) = mag (word (l%3) (g.map (· % 3)) (t%3)) := by sorry
theorem fibre_value (l g t m w) (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3)
    (hw : w ∈ lifts l g t m) :
    w.count true = g.length + 1 ∧ w.count false = l + (g.sum + t) + 3*m ∧
    absDet w = absDet (word l g t) := by sorry
theorem fibre_extremal (l g t m) (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3) :
    (∀ w ∈ lifts l g t m, champion w) ↔
    absDet (word l g t) = peak (g.length+1) (l+(g.sum+t)+3*m) := by sorry
theorem example_size :
    (lifts 0 (skeleton 7 4) 0 1).length + (lifts 0 (skeleton 7 4).reverse 0 1).length +
    (lifts 0 (skeleton 4 7) 0 0).length + (lifts 0 (skeleton 4 7).reverse 0 0).length = 28 := by sorry
theorem zero_fibre (r : Nat) :
    ([pad r []] : List (List Bool)).Nodup ∧
    ([pad r []] : List (List Bool)).length = choose (r/3) 0 ∧
    (∀ w : List Bool, w ∈ [pad r []] ↔
      w.count true = 0 ∧ w.count false = r ∧ absDet w = peak 0 r) := by sorry
end Signs
end
section -- Tail
namespace Signs
def onset (n : Nat) : Nat := if n % 3 = 0 then n-4 else n-2
theorem shift (n r : Nat) (hn : 2 ≤ n) :
    top n r ≤ top n (r+3) ∧
    (top n r = top n (r+3) ↔
      pick n r = pick n (r+3) ∨ pick n r = n - pick n (r+3)) := by sorry
theorem tail_period (n r : Nat) (hn : 2 ≤ n) (hr : onset n ≤ r) :
    top n r = top n (r+3) := by sorry
theorem last_jump (n r : Nat) (hn : 2 ≤ n) (hr : onset n = r+1) :
    top n r < top n (r+3) := by sorry
theorem exact_onset (n s : Nat) (hn : 2 ≤ n) :
    (∀ r, s ≤ r → peak (n+1) r = peak (n+1) (r+3)) ↔ onset n ≤ s := by sorry
theorem least_period (q s p : Nat) (hq : 3 ≤ q)
    (h : ∀ r, s ≤ r → peak q r = peak q (r+p)) : p % 3 = 0 := by sorry
end Signs
end
section -- Stern
namespace Signs
def sternPair : List Bool → Int × Int
  | [] => (1,1)
  | false :: w => ((sternPair w).1, (sternPair w).1 + (sternPair w).2)
  | true :: w => ((sternPair w).1 + (sternPair w).2, (sternPair w).2)
def translate : List Bool → List Bool
  | [] => []
  | b :: w => (if w.length % 2 = 0 then b else !b) :: translate w
theorem translate_length (w) : (translate w).length = w.length := by sorry
theorem translate_involution (w) : translate (translate w) = w := by sorry
theorem stern_pair (w) : sternPair (translate w) =
    if w.length % 2 = 0 then run w else (run w).swap := by sorry
theorem stern_insertion (w) :
    (sternPair (translate w)).1 + (sternPair (translate w)).2 = val w := by sorry
end Signs
end
section -- Deficit
namespace Signs
open Blocks
def weightedBest (α β : Int) (a b : Nat) : Int :=
  if β ≤ α then β * C a b + (α-β) * X a b else α * C a b + (β-α) * X b a
def deficit (α β : Int) (w : List Bool) : Int :=
  weightedBest α β (w.count false) (w.count true) - (α * (run w).1 + β * (run w).2)
def penalty (d : Int) (a b : Nat) : Int := 2 * max d 0 * f a * f b
theorem penalty_pos (d : Int) (a b : Nat) :
    0 < penalty d a b ↔ 0 < d ∧ 0 < a ∧ 0 < b := by sorry
theorem deficit_nil (α β : Int) : deficit α β [] = 0 := by sorry
theorem deficit_start (w : List Bool) :
    deficit 1 1 w = C (w.count false) (w.count true) - val w := by sorry
theorem deficit_P (α β : Int) (w : List Bool) (hβ : 0 < β) :
    deficit α β (false :: w) =
      penalty (β-α) (w.count false+1) (w.count true) + deficit (α+β) α w := by sorry
theorem deficit_B (α β : Int) (w : List Bool) (hα : 0 < α) :
    deficit α β (true :: w) =
      penalty (α-β) (w.count false) (w.count true+1) + deficit β (α+β) w := by sorry
def stepRow (α β : Int) (p : Bool) : Int × Int :=
  if p then (β, α+β) else (α+β, α)
def charge (α β : Int) (p : Bool) (w : List Bool) : Int :=
  penalty (if p then α-β else β-α) ((p::w).count false) ((p::w).count true)
theorem charge_nonneg (α β : Int) (p : Bool) (w : List Bool) :
    0 ≤ charge α β p w := by sorry
theorem charge_start (p : Bool) (w : List Bool) : charge 1 1 p w = 0 := by sorry
theorem charge_switch (α β : Int) (hα : 0 < α) (hβ : 0 < β)
    (p q : Bool) (w : List Bool) :
    0 < charge (stepRow α β p).1 (stepRow α β p).2 q w ↔ p ≠ q ∧ 0 < w.count p := by sorry
def chargeSum (α β : Int) : List Bool → Int
  | [] => 0
  | p :: w => charge α β p w + chargeSum (stepRow α β p).1 (stepRow α β p).2 w
theorem deficit_sum (α β : Int) (w : List Bool) (hα : 0 < α) (hβ : 0 < β) :
    deficit α β w = chargeSum α β w := by sorry
theorem exact_loss (w : List Bool) :
    C (w.count false) (w.count true) - val w = chargeSum 1 1 w := by sorry
end Signs
end
section -- Small
namespace Signs
def lowValue (q j : Nat) : Int :=
  match q with
  | 2 => if j = 2 then 0 else 1
  | 3 => if j = 1 then 2 else 3
  | 4 => if j = 0 then 4 else 5
  | _ => 0
def lowSecond (q r : Nat) : Option Int :=
  if q = 0 ∨ 4 < q ∨ r = 0 ∨ (q = 1 ∧ r%3 ≠ 0) then none else some (lowValue q (r%3))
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
      peak q j = lowValue q j + (if q = 4 ∧ j = 0 then 4 else 2) := by sorry
theorem sample_word (q r : Nat) (hq : q ≤ 4) (hp : 0 < q) (hr : 0 < r)
    (h : q ≠ 1 ∨ r%3 = 0) :
    (∃ w : List Bool, w.count true = q ∧ w.count false = r ∧ absDet w = lowValue q (r%3)) ∧
    peak q r = lowValue q (r%3) + (if q = 4 ∧ r%3 = 0 then 4 else 2) := by sorry
theorem absDet_parity (w : List Bool) : absDet w % 2 = f (w.length+2) % 2 := by sorry
theorem small_second (q r : Nat) (hq : q ≤ 4) :
    match lowSecond q r with
    | none => ∀ w : List Bool, w.count true = q → w.count false = r → absDet w = peak q r
    | some d =>
      d < peak q r ∧
      (∃ w : List Bool, w.count true = q ∧ w.count false = r ∧ absDet w = d) ∧
      (∀ w : List Bool, w.count true = q → w.count false = r →
        absDet w < peak q r → absDet w ≤ d) := by sorry
theorem small_tie :
    lowSecond 4 2 = some 5 ∧
    clean 0 [1,0,1] 0 ∧ ¬clean 0 [0,0,0] 2 ∧
    absDet (word 0 [1,0,1] 0) = 5 ∧ absDet (word 0 [0,0,0] 2) = 5 := by sorry
end Signs
end
section -- Shape
namespace Signs
def sandwich (p : Bool) (i b k : Nat) : List Bool :=
  List.replicate i p ++ List.replicate b (!p) ++ List.replicate k p
def triCost (i b k : Nat) : Int := f (i+k)*f b + 2*f i*f b*f k
end Signs
end
section -- Cuts
namespace Signs
theorem sandwich_counts (p : Bool) (i b k : Nat) :
    (sandwich p i b k).count p = i+k ∧ (sandwich p i b k).count (!p) = b ∧
    (sandwich p i b k).length = i+b+k := by sorry
def bestCut (i k : Nat) : Prop := i+k = 2 ∨ i = 2 ∨ k = 2
theorem split_strict (i b k : Nat) (hi : 0 < i) (hb : 0 < b) (hk : 0 < k)
    (h : ¬ bestCut i k) : triCost 2 b (i+k-2) < triCost i b k := by sorry
def available (n r : Nat) (w : List Bool) : Prop :=
  w.length = n ∧ ok n r (w.count true)
theorem available_clean (l g t) (hc : clean l g t) :
    available g.length (l+(g.sum+t)) (bits g) := by sorry
theorem lift_available (n r w) (hw : available n r w) :
    ∃ v : List Bool, v.count true = n+1 ∧ v.count false = r ∧ absDet v = val w := by sorry
end Signs
end
section -- Runs
namespace Signs
open Blocks
theorem sandwich_val (p : Bool) (i b k : Nat) :
    val (sandwich p i b k) = f (i+b+k+3) - triCost i b k := by sorry
theorem turn_max (p : Bool) (i : Nat) (w : List Bool) :
    val (List.replicate i p ++ ((!p) :: w)) ≤
      val (sandwich p i (w.count (!p) + 1) (w.count p)) ∧
    (val (List.replicate i p ++ ((!p) :: w)) =
      val (sandwich p i (w.count (!p) + 1) (w.count p)) →
      List.replicate i p ++ ((!p) :: w) = sandwich p i (w.count (!p) + 1) (w.count p)) := by sorry
theorem first_run (w : List Bool) (h : ¬ Sorted w) :
    ∃ (p : Bool) (i b k : Nat), 0 < i ∧ 0 < b ∧ 0 < k ∧
      w.count p = i+k ∧ w.count (!p) = b ∧
      val w ≤ val (sandwich p i b k) ∧
      (val w = val (sandwich p i b k) → w = sandwich p i b k) := by sorry
end Signs
end
section -- Products
namespace Signs
theorem band_cost (n j : Nat) (_hn : 2 ≤ n) (hj : j ≤ n) :
    cost n j ≤ f (n-1) := by sorry
theorem tri_band (i b k : Nat) (hi : 0 < i) (hb : 0 < b) (hk : 0 < k) :
    f (i+b+k-1) ≤ triCost i b k ∧
      (triCost i b k = f (i+b+k-1) ↔ i=2 ∧ b=2 ∧ k=2) := by sorry
theorem tri_floor (i b k : Nat) (_hi : 0 < i) (_hb : 0 < b) (_hk : 0 < k)
    (hn : 4 ≤ i+b+k) : triCost i b k < f (i+b+k+1) := by sorry
end Signs
end
section -- Band
namespace Signs
def threshold (n : Nat) := f (n+3) - f (n-1)
theorem threshold_gt (n : Nat) (hn : 2 ≤ n) : f (n+2) < threshold n := by sorry
theorem block_level (w : List Bool) (hn : 2 ≤ w.length) (hs : Sorted w) :
    threshold w.length ≤ val w := by sorry
theorem matrix_band (w : List Bool) (hn : 2 ≤ w.length) :
    threshold w.length ≤ val w ↔ Sorted w ∨ ∃ p, w = sandwich p 2 2 2 := by sorry
theorem determinant_band (l g t) (hn : 2 ≤ g.length) :
    threshold g.length ≤ absDet (word l g t) ↔
    clean l g t ∧ (Sorted (bits g) ∨ ∃ p, bits g = sandwich p 2 2 2) := by sorry
theorem exceptional_tie :
    peak 7 4 = 31 ∧ threshold 6 = 29 ∧
    val (sandwich true 2 2 2) = 29 ∧ val (List.replicate 5 false ++ [true]) = 29 := by sorry
end Signs
end
section -- Parity
namespace Signs
theorem split_difference (a b : Nat) (hab : b ≤ a) (hb : 3 ≤ b) :
    f (a-2) * f b - f (b-2) * f a = (-1 : Int)^b * f (a-b) := by sorry
theorem split_two (a : Nat) (ha : 3 ≤ a) : f (a-2) * f 2 < 1 * f a := by sorry
theorem split_parity (a b : Nat) (hab : b ≤ a) (hb : 3 ≤ b) :
    (f (a-2) * f b = f (b-2) * f a ↔ a = b) ∧
    (f (a-2) * f b < f (b-2) * f a ↔ b < a ∧ b % 2 = 1) ∧
    (f (b-2) * f a < f (a-2) * f b ↔ b < a ∧ b % 2 = 0) := by sorry
end Signs
end
section -- Runner
namespace Signs
def cutWord (w : List Bool) : Prop :=
  ∃ p i b k, 0 < i ∧ 0 < b ∧ 0 < k ∧ bestCut i k ∧ w = sandwich p i b k
def blockVal (w : List Bool) : Int :=
  f (w.length+3) - f (w.count true) * f (w.count false)
theorem sandwich_lt (p i b k) (hi : 0 < i) (hb : 0 < b) (hk : 0 < k) :
    val (sandwich p i b k) < blockVal (sandwich p i b k) := by sorry
theorem same_block (w v : List Bool) (hl : w.length = v.length)
    (ht : w.count true = v.count true) : blockVal w = blockVal v := by sorry
theorem compress (w : List Bool) (h : ¬Sorted w) :
    ∃ v, cutWord v ∧ v.length = w.length ∧ v.count true = w.count true ∧
      val w ≤ val v ∧ val v < blockVal v ∧ (val w = val v → w = v) := by sorry
def candidate (n r : Nat) (w : List Bool) : Prop :=
  available n r w ∧ val w < top n r ∧
  (Sorted w ∨ (blockVal w = top n r ∧ cutWord w))
theorem block_top {n r w} (hn : 2 ≤ n) (h : available n r w) :
    blockVal w ≤ top n r := by sorry
theorem dominate {n r w} (hn : 2 ≤ n) (h : available n r w) (hv : val w < top n r) :
    ∃ v, candidate n r v ∧ val w ≤ val v ∧ (val w = val v → w = v) := by sorry
theorem candidate_floor {n r w} (hn : 4 ≤ n) (h : candidate n r w) : f (n+2) < val w := by sorry
theorem candidate_exists (n r) (hn : 4 ≤ n) (hr : 0 < r) : ∃ w, candidate n r w := by sorry
def isSecond (q r : Nat) (w : List Bool) : Prop :=
  w.count true = q ∧ w.count false = r ∧ absDet w < peak q r ∧
  ∀ v : List Bool, v.count true = q → v.count false = r →
    absDet v < peak q r → absDet v ≤ absDet w
def bestCandidate (n r : Nat) (u : List Bool) : Prop :=
  candidate n r u ∧ ∀ v, candidate n r v → val v ≤ val u
theorem below_dominated (n r w) (hn : 4 ≤ n) (hr : 0 < r)
    (hp : w.count true = n+1) (hm : w.count false = r) (hw : absDet w < top n r) :
    ∃ v, candidate n r v ∧ absDet w ≤ val v ∧
      (absDet w = val v → ∃ l g t, w = word l g t ∧ clean l g t ∧ bits g = v) := by sorry
theorem second_iff (n r w) (hn : 4 ≤ n) (hr : 0 < r) :
    isSecond (n+1) r w ↔ w.count true = n+1 ∧ w.count false = r ∧
    ∃ l g t, w = word l g t ∧ clean l g t ∧ bestCandidate n r (bits g) := by sorry
theorem second_exists (n r) (hn : 4 ≤ n) (hr : 0 < r) :
    ∃ w, isSecond (n+1) r w := by sorry
theorem no_second_zero (q w) : ¬isSecond q 0 w := by sorry
end Signs
end
section -- Fixed
namespace Signs
def cutFactor (m : Nat) := if m = 2 then (1 : Int) else f (m-2)
theorem cut_product (i k : Nat) (hi : 0 < i) (hk : 0 < k) :
    cutFactor (i+k) ≤ f i * f k ∧ (f i * f k = cutFactor (i+k) ↔ bestCut i k) := by sorry
theorem cut_value (p i b k) (hi : 0 < i) (hk : 0 < k) (h : bestCut i k) :
    val (sandwich p i b k) = blockVal (sandwich p i b k) - 2*cutFactor (i+k)*f b := by sorry
def sameCounts (v w : List Bool) : Prop :=
  v.length = w.length ∧ v.count true = w.count true
theorem fixed_second (w : List Bool) :
    (¬Sorted w ∧ ∀ v, sameCounts v w → ¬Sorted v → val v ≤ val w) ↔
    (cutWord w ∧ ∀ v, sameCounts v w → cutWord v → val v ≤ val w) := by sorry
theorem example_cuts :
    val (sandwich false 2 4 5) = 308 ∧ val (sandwich true 2 7 2) = 312 ∧
    (lifts 0 (skeleton 5 1) 0 1).length + (lifts 0 (skeleton 5 1).reverse 0 1).length +
    (lifts 0 [1,1,0,0,1,1] 0 0).length = 17 := by sorry
end Signs
end
section -- Bridge
namespace Signs
theorem quota_deficit (l g t) (hn : 2 ≤ g.length) (hc : clean l g t) :
    let n := g.length
    let r := l+(g.sum+t)
    let w := bits g
    cost n (pick n r) ≤ cost n (w.count true) ∧
    peak (n+1) r - absDet (word l g t) =
      cost n (w.count true) - cost n (pick n r) + chargeSum 1 1 w := by sorry
namespace Continuant
def A (t : Int) (v : V) : V := (t*v.1+v.2,v.1)
def units : Nat → V → V
  | 0,v => v
  | m+1,v => addStep (units m v)
theorem collapse_two (v : V) :
    addStep (addStep v).swap = A 2 v := by sorry
theorem collapse_three (v : V) :
    addStep (addStep (addStep v).swap).swap = A 3 v := by sorry
theorem one_three (i k) : val (sandwich false i 1 k) =
    (units i (A 3 (units k (1,0)))).1 := by sorry
theorem two_twos (i b k) : val (sandwich false i (b+2) k) =
    (units i (A 2 (units b (A 2 (units k (1,0)))))).1 := by sorry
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
theorem join (u v : Int) (x : V) : A u (A v x).swap = A (u+v) x := by sorry
theorem switch_encoding (w : List Bool) :
    (column (entries w)).1 = val w ∧ (entries w).sum = w.length+2 ∧
    (entries w).sum - (entries w).length = changes w := by sorry
end Continuant
end Signs
end
section -- Window
namespace Signs
theorem fib_difference (b t : Nat) : ∀ a : Nat,
    f (a+t) * f (b+t) - f t * f (a+b+t) = (-1:Int)^t * (f a * f b) := by sorry
theorem even_cost {n j t : Nat} (he : t % 2 = 0) (hl : t < j) (hr : t < n-j) :
    cost n t < cost n j := by sorry
def near (n j : Nat) : Prop := j ≤ 10 ∨ n-j ≤ 10
theorem two_better (n r j) (hj : ok n r j) (h : ¬near n j) :
    ∃ i k, ok n r i ∧ ok n r k ∧ k ≤ 10 ∧ cost n i < cost n k ∧ cost n k < cost n j := by sorry
theorem window_improves {n r w} (hn : 4 ≤ n) (hc : candidate n r w)
    (h : ¬near n (w.count true)) :
    ∃ v, candidate n r v ∧ near n (v.count true) ∧ val w < val v := by sorry
theorem window_iff (n r w) (hn : 4 ≤ n) :
    bestCandidate n r w ↔ candidate n r w ∧ near n (w.count true) ∧
      ∀ v, candidate n r v → near n (v.count true) → val v ≤ val w := by sorry
theorem sharp_window :
    top 20 10 = 25696 ∧ threshold 20 = 24476 ∧
    (∀ j : Fin 11, ok 20 10 j.val ↔ j.val = 1 ∨ j.val = 4 ∨ j.val = 7 ∨ j.val = 10) ∧
    f 23 - cost 20 1 = 24476 ∧ f 23 - cost 20 4 = 25696 ∧
    f 23 - cost 20 7 = 25628 ∧ f 23 - cost 20 10 = 25632 := by sorry
theorem sharp_second (w) (hw : bestCandidate 20 10 w) :
    val w = 25632 ∧ w.count true = 10 ∧ w.count false = 10 := by sorry
theorem second_in_band {n r w v} (hn : 4 ≤ n) (hw : bestCandidate n r w)
    (hv : available n r v) (hs : Sorted v) (he : val v < top n r) :
    threshold n ≤ val w ∧
    (Sorted w ∨ (n = 6 ∧ val v = val w ∧ ∃ p, w = sandwich p 2 2 2)) := by sorry
theorem seventeen (w) :
    bestCandidate 6 4 w ↔
    w = [false,false,false,false,false,true] ∨ w = [true,false,false,false,false,false] ∨
    w = [true,true,false,false,true,true] := by sorry
end Signs
end
section -- Details
namespace Signs
theorem exact_rotations (x y : Int) :
    rot 1 (rot 1 (rot 1 (x,y))) = (-x,-y) ∧
    addStep (rot 1 (x,y)) = (y,x+y) ∧ addStep (rot 2 (x,y)) = (-x,y) ∧
    (rot 1 (x,y)).1 + (rot 1 (x,y)).2 = y ∧
    (rot 2 (x,y)).1 + (rot 2 (x,y)).2 = -x := by sorry
theorem initial_vectors :
    core [] 0 = (1,1) ∧ core [] 1 = (0,1) ∧ core [] 2 = (-1,0) := by sorry
theorem insert_three (u v : List Bool) :
    det ((u ++ pad 3 v).length+1) (tri (u ++ pad 3 v)) =
      -det ((u ++ v).length+1) (tri (u ++ v)) := by sorry
theorem residual_feasibility (l g t r) (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3) :
    (∃ a d c, a % 3 = l ∧ d.map (· % 3) = g ∧ c % 3 = t ∧
      (word a d c).count false = r) ↔ l+(g.sum+t) ≤ r ∧ (l+(g.sum+t))%3 = r%3 := by sorry
theorem explicit_word (a b l : Nat) :
    word l (skeleton a b) 0 = List.replicate l false ++
    List.replicate (a+1) true ++ (List.replicate b [false,true]).flatten := by sorry
theorem cost_margin (n j : Nat) (hj : j ≤ n) :
    f (n+1)-cost n j = f (j+1)*f (n-j+1) ∧ cost n j = cost n (n-j) ∧
    (cost n j = 0 ↔ j = 0 ∨ j = n) := by sorry
theorem end_costs (n : Nat) :
    (4 ≤ n → cost n 1-cost n 2 = f (n-3) ∧ 0 < f (n-3)) ∧
    (5 ≤ n → cost n 1-cost n 4 = 2*f (n-5)) ∧
    (7 ≤ n → cost n 3-cost n 4 = f (n-7)) ∧
    (n = 6 → cost n 3 = 4 ∧ cost n 4 = 3) := by sorry
theorem path_parity_counts (w : List Bool) :
    det (w.length+1) (tri w) =
      (((independentMasks w.length).filter (fun m => hits w m % 2 == 0)).length : Int) -
      ((independentMasks w.length).filter (fun m => hits w m % 2 == 1)).length := by sorry
theorem original_maximizers (l : Nat) (g : List Nat) (t n r : Nat) (hn : 2 ≤ n) (hl : g.length = n)
    (hr : l+(g.sum+t) = r) :
    absDet (word l g t) = f (n+3) - cost n (pick n r) ↔
      clean l g t ∧ Sorted (bits g) ∧ ok n r ((bits g).count true) ∧
      ((bits g).count true = pick n r ∨ (bits g).count true = n-pick n r) := by sorry
end Signs
end
section -- Census
namespace Signs
namespace Census
def weight (q r s : Nat) : Nat :=
  if s ≤ r ∧ s % 3 = r % 3 then choose (q + (r-s)/3) q else 0
def residues : Nat → List (List Nat)
  | 0 => [[]]
  | m+1 => (residues m).flatMap fun g => [0::g, 1::g, 2::g]
def lowCount (q r : Nat) : Nat :=
  match lowSecond q r with
  | none => 0
  | some d =>
    ((residues (q-1)).map fun g =>
      ([0,1,2].map fun t =>
        ([0,1,2].map fun l =>
          if readV (rot l (core g t)) = d then weight q r (l + g.sum + t)
          else 0).sum).sum).sum
def cuts (p : Bool) (a b : Nat) : List (List Bool) :=
  if 2 ≤ a ∧ 0 < b then
    let i := if a = 2 then 1 else 2
    [sandwich p i b (a-i), sandwich p (a-i) b i]
  else []
def shapes (a b : Nat) : List (List Bool) :=
  let x := List.replicate a false
  let y := List.replicate b true
  ([x ++ y, y ++ x] ++ cuts false a b ++ cuts true b a).eraseDups
def entries (q r : Nat) : List (Int × Nat) :=
  let n := q-1
  (List.range (min n r + 1)).flatMap fun j =>
    if ok n r j then
      (shapes (n-j) j).map fun w => (val w, weight q r j)
    else []
def highCount (q r : Nat) : Nat :=
  let rows := entries q r
  let first : Int := rows.foldl (fun d row => max d row.1) (-1)
  let rest := rows.filter fun row => row.1 < first
  let second : Int := rest.foldl (fun d row => max d row.1) (-1)
  (rest.map fun row => if row.1 = second then row.2 else 0).sum
def count (q r : Nat) : Nat :=
  if r = 0 then 0 else if q ≤ 4 then lowCount q r else highCount q r
def totals (limit : Nat) : Nat × Nat × Nat :=
  let counts := (List.range (limit+1)).flatMap fun q =>
    (List.range (limit-q+1)).map (count q)
  (counts.length, (counts.filter (· > 0)).length, counts.sum)
end Census
theorem census_sizes :
    2^17 - 1 = (131071 : Nat) ∧ 2^21 - 1 = (2097151 : Nat) := by sorry
theorem census_totals : Census.totals 20 = (231, 177, 12732) := by sorry
end Signs
end
