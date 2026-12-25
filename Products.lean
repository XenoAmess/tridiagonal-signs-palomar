module

public import Shape

@[expose] public section

namespace Signs

private theorem fib_back (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    f (a+b-1) = f (a-1)*f (b-1) + f a*f b := by
  have h := (Blocks.fibSum (a-1) (b-1)).1
  rwa [show a-1+(b-1)+1 = a+b-1 by omega,
    show a-1+1 = a by omega, show b-1+1 = b by omega] at h

theorem band_cost (n j : Nat) (_hn : 2 ≤ n) (hj : j ≤ n) :
    cost n j ≤ f (n-1) := by
  unfold cost
  by_cases he : j = 0 ∨ j = n
  · rcases he with he | he <;> simpa [he, f] using f_nonneg (n-1)
  · have h := fib_back j (n-j) (by omega) (by omega)
    rw [Nat.add_sub_of_le hj] at h
    have := Int.mul_nonneg (f_nonneg (j-1)) (f_nonneg (n-j-1))
    omega

private theorem fib_inc (i : Nat) :
    f i ≤ f (i+1) ∧ (f i = f (i+1) → i = 1) := by
  cases i with
  | zero => decide
  | succ i =>
    change f (i+1) ≤ f (i+2) ∧ (f (i+1) = f (i+2) → i+1 = 1)
    rw [show f (i+2) = f i + f (i+1) by rw [f]]
    have := f_nonneg i
    constructor
    · omega
    · intro h
      have h0 : f i = 0 := by omega
      cases i with
      | zero => rfl
      | succ j => have := f_pos j; omega

private theorem prod_inc {u v x y : Int}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 < x) (hy : 0 < y)
    (a : u ≤ x) (b : v ≤ y) :
    u*v ≤ x*y ∧ (u*v = x*y → u = x ∧ v = y) := by
  constructor
  · exact Int.mul_le_mul a b hv (by omega)
  · intro h
    constructor
    · by_cases hux : u = x
      · exact hux
      have := Int.mul_le_mul_of_nonneg_left b hu
      have := Int.mul_lt_mul_of_pos_right (show u < x by omega) hy
      omega
    · by_cases hvy : v = y
      · exact hvy
      have := Int.mul_le_mul_of_nonneg_right a hv
      have := Int.mul_lt_mul_of_pos_left (show v < y by omega) hx
      omega

/-- Both bounds are sharp only for the pair of indices (1,1). -/
private theorem outer (i k : Nat) :
    2*(f i*f k) ≤ f (i+k+1) ∧
    f (i+k+1) ≤ 2*(f (i+1)*f (k+1)) ∧
    (2*(f i*f k) = f (i+k+1) ∨ f (i+k+1) = 2*(f (i+1)*f (k+1)) →
      i = 1 ∧ k = 1) := by
  obtain ⟨hi,ei⟩ := fib_inc i
  obtain ⟨hk,ek⟩ := fib_inc k
  obtain ⟨hp,ep⟩ := prod_inc (f_nonneg i) (f_nonneg k) (f_pos i) (f_pos k) hi hk
  have := (Blocks.fibSum i k).1
  refine ⟨by omega, by omega, ?_⟩
  intro h
  obtain ⟨a,b⟩ := ep (by omega)
  exact ⟨ei a, ek b⟩

theorem tri_band (i b k : Nat) (hi : 0 < i) (hb : 0 < b) (hk : 0 < k) :
    f (i+b+k-1) ≤ triCost i b k ∧
      (triCost i b k = f (i+b+k-1) ↔ i=2 ∧ b=2 ∧ k=2) := by
  have hsum := fib_back (i+k) b (by omega) hb
  rw [show i+k+b = i+b+k by omega] at hsum
  have ho := outer (i-1) (k-1)
  rw [show i-1+(k-1)+1 = i+k-1 by omega, show i-1+1 = i by omega,
    show k-1+1 = k by omega] at ho
  have hi' := f_pos (i-1)
  have hk' := f_pos (k-1)
  have hb' := f_pos (b-1)
  have hf := fib_inc (b-1)
  rw [show i-1+1 = i by omega] at hi'
  rw [show k-1+1 = k by omega] at hk'
  rw [show b-1+1 = b by omega] at hb' hf
  obtain ⟨hprod,eprod⟩ := prod_inc (f_nonneg (i+k-1)) (f_nonneg (b-1))
    (Int.mul_pos (by decide : (0:Int) < 2) (Int.mul_pos hi' hk')) hb' ho.2.1 hf.1
  have hc : triCost i b k = f (i+k)*f b + 2*(f i*f k)*f b := by
    unfold triCost
    grind
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    obtain ⟨he,be⟩ := eprod (by omega)
    obtain ⟨ie,ke⟩ := ho.2.2 (Or.inr he)
    have := hf.2 be
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    decide

theorem tri_floor (i b k : Nat) (_hi : 0 < i) (_hb : 0 < b) (_hk : 0 < k)
    (hn : 4 ≤ i+b+k) : triCost i b k < f (i+b+k+1) := by
  have hsum := (Blocks.fibSum (i+k) b).1
  rw [show i+k+b = i+b+k by omega] at hsum
  have ho := outer i k
  have hf := fib_inc b
  have nn := Int.mul_nonneg (f_nonneg i) (f_nonneg k)
  obtain ⟨hprod,eprod⟩ := prod_inc (by omega : 0 ≤ 2*(f i*f k)) (f_nonneg b)
    (f_pos (i+k)) (f_pos b) ho.1 hf.1
  have hc : triCost i b k = f (i+k)*f b + 2*(f i*f k)*f b := by
    unfold triCost
    grind
  by_cases h : triCost i b k < f (i+b+k+1)
  · exact h
  obtain ⟨he,be⟩ := eprod (by omega)
  obtain ⟨ie,ke⟩ := ho.2.2 (Or.inl he)
  have := hf.2 be
  omega

end Signs
