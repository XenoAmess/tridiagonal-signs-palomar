module

public import Gaps

@[expose] public section

namespace Signs

/-- Binomial coefficients by Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

namespace Lifts

private theorem above (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih k (by omega), ih (k+1) (by omega)]

private theorem diagonal (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, ih, above n (n+1) (by omega)]

/-- Separate the first gap from all later gaps. -/
abbrev Gaps := Nat × List Nat

def encode (a : Nat) : List Nat → List Bool
  | [] => pad a []
  | b::g => pad a (true :: encode b g)

def decode : List Bool → Gaps
  | [] => (0, [])
  | false :: w => ((decode w).1 + 1, (decode w).2)
  | true :: w => (0, (decode w).1 :: (decode w).2)

private theorem decode_pad (k w) :
    decode (pad k w) = ((decode w).1+k, (decode w).2) := by
  induction k <;> simp_all [decode, Nat.add_assoc]

theorem left_inverse (a g) : decode (encode a g) = (a,g) := by
  induction g generalizing a with
  | nil => simp [encode, decode_pad, decode]
  | cons b g ih => simp [encode, decode_pad, decode, ih]

theorem encode_word (l g t) : encode l (g ++ [t]) = word l g t := by
  induction g generalizing l with
  | nil => rfl
  | cons b g ih =>
    simp only [List.cons_append, encode, ih]
    rfl

def consGap (a : Nat) (v : Gaps) : Gaps := (a, v.1 :: v.2)
def triple (v : Gaps) : Gaps := (v.1+3, v.2)

/-- Split according to whether the first gap receives any triples. -/
def fill : Nat → List Nat → Nat → List Gaps
  | a, [], m => [(a+3*m, [])]
  | a, b::g, 0 => (fill b g 0).map (consGap a)
  | a, b::g, m+1 => (fill b g (m+1)).map (consGap a) ++ (fill a (b::g) m).map triple
termination_by _ g m => g.length + m
decreasing_by all_goals simp <;> omega

theorem size (a g m) : (fill a g m).length = choose (m+g.length) g.length := by
  induction g generalizing a m with
  | nil => simp [fill, choose]
  | cons b g ih =>
    induction m with
    | zero => simp [fill, ih, diagonal]
    | succ m hm =>
      rw [fill, List.length_append, List.length_map, List.length_map, ih, hm]
      simp only [List.length_cons, Nat.succ_add, Nat.add_succ, choose]

private theorem sum_mod (h : List Nat) : (h.map (· % 3)).sum ≤ h.sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons k h ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem mem_cons_map (k w a) (s : List Gaps) :
    (k,w) ∈ s.map (consGap a) ↔ k = a ∧ ∃ j h, w = j::h ∧ (j,h) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨j,u⟩, hj, e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨rfl,j,u,rfl,hj⟩
  · rintro ⟨rfl, j, u, rfl, hj⟩
    exact List.mem_map.mpr ⟨(j,u), hj, rfl⟩

private theorem mem_triple_map (k w) (s : List Gaps) :
    (k,w) ∈ s.map triple ↔ ∃ j, k = j+3 ∧ (j,w) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨j,u⟩, hj, e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨j,rfl,hj⟩
  · rintro ⟨j,rfl,hj⟩
    exact List.mem_map.mpr ⟨(j,w), hj, rfl⟩

theorem mem_fill (a g m k w) (ha : a < 3) (hg : ∀ b ∈ g, b < 3) :
    (k,w) ∈ fill a g m ↔
    k % 3 = a ∧ w.map (· % 3) = g ∧ k + w.sum = a + g.sum + 3*m := by
  induction g generalizing a m k w with
  | nil =>
    simp only [fill, List.mem_singleton, Prod.mk.injEq, List.map_eq_nil_iff, List.sum_nil]
    constructor
    · rintro ⟨rfl, rfl⟩
      simp [Nat.mod_eq_of_lt ha]
    · rintro ⟨hk, rfl, hs⟩
      exact ⟨by simpa using hs, rfl⟩
  | cons b g ih =>
    obtain ⟨hb, hrest⟩ : b < 3 ∧ ∀ c ∈ g, c < 3 := by simpa using hg
    have first (n k w) : (k,w) ∈ (fill b g n).map (consGap a) ↔
        k = a ∧ w.map (· % 3) = b::g ∧ k+w.sum = a+(b::g).sum + 3*n := by
      rw [mem_cons_map]
      cases w with
      | nil => simp
      | cons j u =>
        simp only [List.cons.injEq, List.map_cons, List.sum_cons]
        constructor
        · rintro ⟨rfl, z, v, ⟨rfl,rfl⟩, hv⟩
          obtain ⟨hj, hu, hs⟩ := (ih b n j u hb hrest).mp hv
          exact ⟨rfl, ⟨hj, hu⟩, by omega⟩
        · rintro ⟨rfl, ⟨hj,hu⟩, hs⟩
          exact ⟨rfl,j,u,⟨rfl,rfl⟩, (ih b n j u hb hrest).mpr ⟨hj,hu,by omega⟩⟩
    induction m generalizing k w with
    | zero =>
      rw [fill, first]
      constructor
      · rintro ⟨rfl, hw, hs⟩
        exact ⟨Nat.mod_eq_of_lt ha, hw, hs⟩
      · rintro ⟨hk, hw, hs⟩
        have hle := sum_mod w
        rw [hw] at hle
        exact ⟨by omega, hw, hs⟩
    | succ m hm =>
      rw [fill, List.mem_append, first, mem_triple_map]
      constructor
      · rintro (⟨rfl, hw, hs⟩ | ⟨j, rfl, hj⟩)
        · exact ⟨Nat.mod_eq_of_lt ha, hw, hs⟩
        · obtain ⟨hk,hw,hs⟩ := (hm j w).mp hj
          exact ⟨by omega, hw, by omega⟩
      · rintro ⟨hk, hw, hs⟩
        by_cases h : k = a
        · exact .inl ⟨h, hw, hs⟩
        · exact .inr ⟨k-3, by omega, (hm (k-3) w).mpr ⟨by omega, hw, by omega⟩⟩

private theorem nodup_map {α β : Type} (f : α → β) (hf : Function.Injective f)
    {s : List α} (h : s.Nodup) : (s.map f).Nodup := by
  induction s with
  | nil => simp
  | cons v s ih =>
    obtain ⟨hv, hs⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, ih hs⟩
    intro hm
    obtain ⟨u, hu, e⟩ := List.mem_map.mp hm
    exact hv (hf e ▸ hu)

private theorem cons_inj (a : Nat) : Function.Injective (consGap a) := by
  rintro ⟨j,g⟩ ⟨k,h⟩
  simp [consGap]

private theorem triple_inj : Function.Injective triple := by
  rintro ⟨j,g⟩ ⟨k,h⟩
  simp [triple]

private theorem lower (a g m) (v : Gaps) (hv : v ∈ fill a g m) : a ≤ v.1 := by
  induction g generalizing a m v with
  | nil =>
    rw [fill, List.mem_singleton] at hv
    subst v
    simp
  | cons b g _ =>
    induction m generalizing v with
    | zero =>
      rw [fill] at hv
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
      exact Nat.le_refl _
    | succ m ih =>
      rw [fill, List.mem_append] at hv
      rcases hv with hv | hv
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
        exact Nat.le_refl _
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact Nat.le_trans (ih u hu) (Nat.le_add_right u.1 3)

theorem no_repetition (a g m) : (fill a g m).Nodup := by
  induction g generalizing a m with
  | nil => simp [fill]
  | cons b g ih =>
    induction m with
    | zero => rw [fill]; exact nodup_map _ (cons_inj a) (ih b 0)
    | succ m hm =>
      rw [fill]
      refine List.nodup_append.mpr ⟨nodup_map _ (cons_inj a) (ih b (m+1)),
        nodup_map _ triple_inj hm, ?_⟩
      intro x hx y hy e
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      have hl := lower _ _ _ v hv
      have he : a = v.1 + 3 := congrArg Prod.fst e
      omega

private theorem split_last (s : List Nat) (h : s ≠ []) : ∃ u a, s = u ++ [a] := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases hs : s = []
    · exact ⟨[], a, by simp [hs]⟩
    obtain ⟨u,b,rfl⟩ := ih hs
    exact ⟨a::u,b,rfl⟩

end Lifts

open Lifts

theorem word_injective {l g t l' g' t'} (h : word l g t = word l' g' t') :
    l = l' ∧ g = g' ∧ t = t' := by
  rw [← encode_word, ← encode_word] at h
  have he := congrArg decode h
  rw [left_inverse, left_inverse] at he
  obtain ⟨hl, hg⟩ := Prod.mk.inj he
  obtain ⟨eg, et⟩ := List.append_inj' hg rfl
  exact ⟨hl, eg, (List.cons.inj et).1⟩

/-- All words obtained by adding m triples across the gaps, including both ends. -/
def lifts (l : Nat) (g : List Nat) (t m : Nat) : List (List Bool) :=
  (fill l (g ++ [t]) m).map (fun v => encode v.1 v.2)

theorem lifts_length (l g t m) :
    (lifts l g t m).length = choose (m + (g.length+1)) (g.length+1) := by
  simp [lifts, size]

theorem lifts_nodup (l g t m) : (lifts l g t m).Nodup := by
  apply nodup_map _ _ (no_repetition l (g ++ [t]) m)
  rintro ⟨a, u⟩ ⟨b, v⟩ he
  have hf := congrArg decode he
  simpa only [left_inverse] using hf

theorem mem_lifts (l g t m w) (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3) :
    w ∈ lifts l g t m ↔ ∃ l' g' t', w = word l' g' t' ∧ l' % 3 = l ∧
      g'.map (· % 3) = g ∧ t' % 3 = t ∧ w.count false = l + (g.sum + t) + 3*m := by
  have hh : ∀ b ∈ g ++ [t], b < 3 := by
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact hg b h
    · simpa [List.mem_singleton.mp h] using ht
  unfold lifts
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k, v⟩, hkv, rfl⟩
    obtain ⟨hk, hv, hs⟩ := (mem_fill l (g ++ [t]) m k v hl hh).mp hkv
    have hne : v ≠ [] := by intro e; simp [e] at hv
    obtain ⟨u, j, rfl⟩ := split_last v hne
    rw [List.map_append, List.map_singleton] at hv
    obtain ⟨hu, hj⟩ := List.append_inj' hv rfl
    refine ⟨k, u, j, encode_word k u j, hk, hu, (List.cons.inj hj).1, ?_⟩
    simpa [encode_word] using hs
  · rintro ⟨k,u,j,rfl,hk,hu,hj,hs⟩
    refine ⟨(k,u ++ [j]), ?_, encode_word k u j⟩
    apply (mem_fill l (g ++ [t]) m k (u ++ [j]) hl hh).mpr
    exact ⟨hk, by simp [hu,hj], by simpa using hs⟩

/-- Distinct reduced vectors or distinct triple counts give disjoint families. -/
theorem lifts_unique {l g t m l' g' t' m' w}
    (hl : l < 3) (hg : ∀ b ∈ g, b < 3) (ht : t < 3)
    (hl' : l' < 3) (hg' : ∀ b ∈ g', b < 3) (ht' : t' < 3)
    (hw : w ∈ lifts l g t m) (hw' : w ∈ lifts l' g' t' m') :
    l = l' ∧ g = g' ∧ t = t' ∧ m = m' := by
  obtain ⟨k,u,j,e,hk,hu,hj,hs⟩ := (mem_lifts _ _ _ _ _ hl hg ht).mp hw
  obtain ⟨k',u',j',e',hk',hu',hj',hs'⟩ := (mem_lifts _ _ _ _ _ hl' hg' ht').mp hw'
  obtain ⟨rfl,rfl,rfl⟩ := word_injective (e.symm.trans e')
  have el := hk.symm.trans hk'
  have eg := hu.symm.trans hu'
  have et := hj.symm.trans hj'
  rw [el,eg,et] at hs
  exact ⟨el,eg,et,by omega⟩

end Signs
