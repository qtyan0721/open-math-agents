import Erdos142BlockPacking
import Mathlib.Tactic.Ring

/-!
# Confinement of progressions longer than the geometric scale ratio

For blocks `(a*q^j,b*q^j]` this file treats the range `q < k ≤ 2*q`.
The upper bound counts the terms before and after the last gap. Three
explicit progressions establish the converse, including the two endpoint
patterns in which the first term lies in a different earlier block.
-/

namespace Erdos142Packing

/-- Before the last block a crossing progression can have at most `L` terms,
and inside that block at most `R` terms, under these two gap inequalities. -/
theorem noCrossing_of_capacities {q a b L R : ℕ} (hq : 0 < q) (hs : b ≤ a * q)
    (hleft : b ≤ L * (a * q - b)) (hright : b * q ≤ a * q + R * (a * q - b)) :
    NoCrossing (L + R + 1) q a b := by
  let g := a * q - b
  have hsplit : a * q = b + g := by dsimp [g]; omega
  change b ≤ L * g at hleft
  change b * q ≤ a * q + R * g at hright
  intro x d label _ hm
  have hmon (i j : ℕ) (hij : i ≤ j) (hj : j ≤ L + R) : label i ≤ label j :=
    InBlock.index_mono hq hs (hm i (by omega)) (hm j (by omega))
      (Nat.add_le_add_left (Nat.mul_le_mul_right d hij) x)
  suffices hends : label (L + R) = label 0 by
    intro i hi
    have h₀ := hmon 0 i (by omega) (by omega)
    have h₁ := hmon i (L + R) (by omega) (by omega)
    omega
  by_contra hne
  have ho := hmon 0 (L + R) (by omega) (by omega)
  have hlt : label 0 < label (L + R) := by omega
  obtain ⟨j, hj⟩ : ∃ j, label (L + R) = j + 1 := ⟨label (L + R) - 1, by omega⟩
  let S := q ^ j
  have hprev (i : ℕ) (hi : i ≤ L + R) (hl : label i ≤ j) : x + i * d ≤ b * S :=
    (hm i (by omega)).2.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hq hl))
  have hlast := hm (L + R) (by omega)
  change a * q ^ label (L + R) < x + (L + R) * d ∧ _ at hlast
  rw [hj, Nat.pow_succ', ← Nat.mul_assoc, ← Nat.mul_assoc] at hlast
  change (a * q) * S < x + (L + R) * d ∧ x + (L + R) * d ≤ (b * q) * S at hlast
  have hcases (i : ℕ) (hi : i ≤ L + R) :
      x + i * d ≤ b * S ∨ (a * q) * S < x + i * d := by
    by_cases h : label i ≤ j
    · exact Or.inl (hprev i hi h)
    · have he : label i = j + 1 := by have := hmon i (L + R) hi (by omega); omega
      have hlow := (hm i (by omega)).1
      rw [he, Nat.pow_succ', ← Nat.mul_assoc] at hlow
      exact Or.inr hlow
  have hfirst : x ≤ b * S := by simpa using hprev 0 (by omega) (by omega)
  have hscaled : (a * q) * S = b * S + g * S := by rw [hsplit, Nat.add_mul]
  have hstep : g * S < d := by
    by_contra! hsmall
    have stay (i : ℕ) (hi : i ≤ L + R) : x + i * d ≤ b * S := by
      induction i with
      | zero => simpa using hfirst
      | succ i ih =>
        have hp := ih (by omega)
        rcases hcases (i + 1) hi with h | h
        · exact h
        · rw [Nat.add_one_mul] at h
          omega
    have := stay (L + R) (by omega)
    omega
  have hxpos : 0 < x := by
    have hx := (hm 0 (by omega)).1
    simpa using Nat.zero_lt_of_lt hx
  have hp := Nat.mul_le_mul_right S hleft
  rw [Nat.mul_assoc] at hp
  have hLd := Nat.mul_le_mul_left L (Nat.le_of_lt hstep)
  have hL := (hcases L (by omega)).resolve_left (by omega)
  have hr := Nat.mul_le_mul_right S hright
  rw [Nat.add_mul, Nat.mul_assoc R] at hr
  have hRd := Nat.mul_le_mul_left R (Nat.le_of_lt hstep)
  rw [Nat.add_mul] at hlast
  omega

/-- The first two terms and the endpoints of the final run certify a crossing. -/
private theorem crossing_from_three {s q a b x d j₀ j₁ j₂ : ℕ}
    (hd : 0 < d) (hne : j₂ ≠ j₀) (h₀ : InBlock a b q j₀ x)
    (h₁ : InBlock a b q j₁ (x + d)) (hl : a * q ^ j₂ < x + 2 * d)
    (hu : x + (s + 2) * d ≤ b * q ^ j₂) : ¬ NoCrossing (s + 3) q a b := by
  intro h
  let label (i : ℕ) := if i = 0 then j₀ else if i = 1 then j₁ else j₂
  have hm (i : ℕ) (hi : i < s + 3) : InBlock a b q (label i) (x + i * d) := by
    by_cases hz : i = 0
    · subst i; simpa [label] using h₀
    by_cases ho : i = 1
    · subst i; simpa [label] using h₁
    have hlow := Nat.mul_le_mul_right d (show 2 ≤ i by omega)
    have htop := Nat.mul_le_mul_right d (show i ≤ s + 2 by omega)
    simpa only [label, if_neg hz, if_neg ho, InBlock] using
      (show a * q ^ j₂ < x + i * d ∧ x + i * d ≤ b * q ^ j₂ from ⟨by omega, by omega⟩)
  have he := h x d label hd hm 2 (by omega)
  exact hne (by simpa [label] using he)

private theorem block_endpoint {q a b : ℕ} (hq : 0 < q) (hab : a < b) (j : ℕ) :
    InBlock a b q j (b * q ^ j) :=
  ⟨Nat.mul_lt_mul_of_pos_right hab (pow_pos hq _), le_rfl⟩

/-- For length `q+1`, take `b` and a distant right endpoint `b*S`. -/
private theorem crossing_at_ratio_succ {q s a b : ℕ} (hq : 2 ≤ q) (hk : s + 2 = q)
    (hab : a < b) (hbad : a * q < 2 * b) : ¬ NoCrossing (s + 3) q a b := by
  let j := b + 1
  let S := q ^ j
  have hS : b + 1 < S := Nat.lt_pow_self (by omega)
  have hybig : b < b * S := by
    simpa only [Nat.mul_one] using
      Nat.mul_lt_mul_of_pos_left (show 1 < S by omega) (show 0 < b by omega)
  let d := b * S - b
  have hd : 0 < d := by dsimp [d]; omega
  have hy : b + d = b * S := by dsimp [d]; omega
  have hscale := Nat.mul_le_mul_right S (show a * q + 1 ≤ 2 * b by omega)
  rw [Nat.add_one_mul, Nat.mul_assoc 2 b S] at hscale
  have hlow : (a * q) * S < b + 2 * d := by omega
  have hu : b + (s + 2) * d ≤ (b * q) * S := by
    have h := Nat.mul_le_mul_right b (show 1 ≤ q by omega)
    simp only [Nat.one_mul] at h
    calc
      b + (s + 2) * d ≤ q * b + q * d := by rw [hk]; omega
      _ = q * (b + d) := (Nat.mul_add ..).symm
      _ = (b * q) * S := by rw [hy]; ring
  apply crossing_from_three (j₀ := 0) (j₁ := j) (j₂ := j + 1) hd (by omega)
  · simpa using block_endpoint (by omega : 0 < q) hab 0
  · rw [hy]; exact block_endpoint (by omega) hab j
  · rw [Nat.pow_succ', ← Nat.mul_assoc]; exact hlow
  · rw [Nat.pow_succ', ← Nat.mul_assoc]; exact hu

/-- For length `q+2`, the progression runs from `b` to `b*q^2` with step `(q-1)*b`. -/
private theorem crossing_at_ratio_add_two {q u a b : ℕ} (hq : q = u + 1)
    (hu : 0 < u) (hab : a < b) (hbad : (a * q) * q < (q + u) * b) :
    ¬ NoCrossing (u + 3) q a b := by
  let d := u * b
  have hd : 0 < d := Nat.mul_pos hu (by omega)
  have hy : b + d = b * q := by dsimp [d]; rw [hq]; ring
  apply crossing_from_three (j₀ := 0) (j₁ := 1) (j₂ := 2) hd (by decide)
  · simpa using block_endpoint (by omega : 0 < q) hab 0
  · rw [hy]; simpa using block_endpoint (by omega : 0 < q) hab 1
  · calc
      a * q ^ 2 = (a * q) * q := by ring
      _ < (q + u) * b := hbad
      _ = b + 2 * d := by dsimp [d]; rw [hq]; ring
  · exact le_of_eq (by dsimp [d]; rw [hq]; ring)

/-- When the earlier block is wide enough for two terms, land one unit past
the left boundary of the next block on the third term. -/
private theorem crossing_from_one_earlier_block {q s a b g : ℕ} (hq : 2 ≤ q)
    (hsplit : a * q = b + g) (hwidth : a + g < b)
    (hslack : b + (s + 1) * g < b * q) : ¬ NoCrossing (s + 3) q a b := by
  let j := s + 2
  let S := q ^ j
  have hS : s + 2 < S := Nat.lt_pow_self (by omega)
  let d := g * S + 1
  let x := b * S - d
  have hroom := Nat.mul_le_mul_right S (show a + g + 1 ≤ b by omega)
  rw [Nat.add_one_mul, Nat.add_mul] at hroom
  have hy : x + d = b * S := by dsimp [x, d]; omega
  have hx : InBlock a b q j x := by
    change a * S < x ∧ x ≤ b * S
    dsimp only [x, d]
    omega
  have hlow : (a * q) * S < x + 2 * d := by
    calc
      (a * q) * S = b * S + g * S := by rw [hsplit, Nat.add_mul]
      _ < (x + d) + d := by rw [hy]; dsimp [d]; omega
      _ = x + 2 * d := by ring
  have hu : x + (s + 2) * d ≤ (b * q) * S := by
    calc
      x + (s + 2) * d = (x + d) + (s + 1) * d := by ring
      _ = (b + (s + 1) * g) * S + (s + 1) := by rw [hy]; dsimp [d]; ring
      _ ≤ (b + (s + 1) * g + 1) * S := by rw [Nat.add_one_mul (b + (s + 1) * g) S]; omega
      _ ≤ (b * q) * S := Nat.mul_le_mul_right S hslack
  apply crossing_from_three (j₀ := j) (j₁ := j) (j₂ := j + 1)
    (show 0 < d by dsimp [d]; omega) (by omega) hx
  · rw [hy]; exact block_endpoint (by omega) (by omega) j
  · rw [Nat.pow_succ', ← Nat.mul_assoc]; exact hlow
  · rw [Nat.pow_succ', ← Nat.mul_assoc]; exact hu

/-- Exact confinement criterion for progression lengths above the ratio and
up to twice the ratio. Equality is on the side of confinement. -/
theorem noCrossing_iff_of_ratio_lt {q k a b : ℕ} (hq : 2 ≤ q) (hlo : q < k)
    (hhi : k ≤ 2 * q) (hab : a ≤ b) (hs : b ≤ a * q) :
    NoCrossing k q a b ↔ (q + (k - 3)) * b ≤ (k - 2) * (a * q) := by
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 3 := ⟨k - 3, by omega⟩
  rcases eq_or_lt_of_le hab with rfl | hab
  · constructor
    · intro _
      have hmul := Nat.mul_le_mul_left s hs
      rw [show s + 3 - 3 = s by omega, show s + 3 - 2 = s + 1 by omega,
        Nat.add_mul, Nat.add_one_mul, Nat.mul_comm q a]
      omega
    · intro _ x d label _ hm
      have h₀ := hm 0 (by omega)
      exact (Nat.not_lt_of_ge h₀.2 h₀.1).elim
  obtain ⟨u, hu⟩ : ∃ u, q = u + 1 := ⟨q - 1, by omega⟩
  let g := a * q - b
  have hsplit : a * q = b + g := by dsimp [g]; omega
  have h₁ : (q + s) * b = (s + 1) * b + u * b := by rw [hu]; ring
  have h₂ : (s + 1) * (a * q) = (s + 1) * b + (s + 1) * g := by rw [hsplit, Nat.mul_add]
  rw [show s + 3 - 3 = s by omega, show s + 3 - 2 = s + 1 by omega, h₁, h₂,
    Nat.add_le_add_iff_left]
  constructor
  · intro h
    by_contra! bad
    by_cases hfirst : s + 2 = q
    · rw [show s + 1 = u by omega] at bad
      have := Nat.lt_of_mul_lt_mul_left bad
      exact crossing_at_ratio_succ hq hfirst hab (by omega) h
    by_cases hnext : s = u
    · subst s
      have hbad : (a * q) * q < (q + u) * b := by
        calc
          (a * q) * q = b * q + (u + 1) * g := by rw [hsplit, hu]; ring
          _ < b * q + u * b := Nat.add_lt_add_left bad _
          _ = (q + u) * b := by ring
      exact crossing_at_ratio_add_two hu (by omega) hab hbad h
    have hgb : (q + 1) * g < u * b :=
      lt_of_le_of_lt (Nat.mul_le_mul_right g (show q + 1 ≤ s + 1 by omega)) bad
    have hwidth : a + g < b := by
      apply Nat.lt_of_mul_lt_mul_left (a := q)
      calc
        q * (a + g) = b + (q + 1) * g := by rw [Nat.mul_add, Nat.mul_comm q a, hsplit]; ring
        _ < b + u * b := Nat.add_lt_add_left hgb _
        _ = q * b := by rw [hu]; ring
    have hslack : b + (s + 1) * g < b * q := by
      calc
        b + (s + 1) * g < b + u * b := Nat.add_lt_add_left bad _
        _ = b * q := by rw [hu]; ring
    exact crossing_from_one_earlier_block hq hsplit hwidth hslack h
  · intro h
    have hleft : b ≤ 2 * g := by
      apply Nat.le_of_mul_le_mul_left (c := u) _ (by omega)
      calc
        u * b ≤ (s + 1) * g := h
        _ ≤ (2 * u) * g := Nat.mul_le_mul_right g (by omega)
        _ = u * (2 * g) := by ring
    have hright : b * q ≤ a * q + s * g := by
      calc
        b * q = b + u * b := by rw [hu]; ring
        _ ≤ b + (s + 1) * g := Nat.add_le_add_left h _
        _ = a * q + s * g := by rw [hsplit]; ring
    rw [show s + 3 = 2 + s + 1 by omega]
    exact noCrossing_of_capacities (by omega) hs hleft hright

/-- At the exact threshold the integer endpoints can be taken to be
`(q+k-3)*n` and `(k-2)*q*n`. All progression lengths `l ≥ k` are confined. -/
theorem sum_maxCard_at_ratio_threshold {q k l : ℕ} (hq : 2 ≤ q) (hlo : q < k)
    (hhi : k ≤ 2 * q) (hl : k ≤ l) (n J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), Set.IsAPOfLengthFree.maxCard l ((q - 1) * (k - 3) * n * q ^ j) ≤
      Set.IsAPOfLengthFree.maxCard l ((k - 2) * q * n * q ^ J - (q + (k - 3)) * n) := by
  obtain ⟨s, hk⟩ : ∃ s, k = s + 3 := ⟨k - 3, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, q = u + 1 := ⟨q - 1, by omega⟩
  let a := (q + s) * n
  let b := (s + 1) * q * n
  have hdiff : b = a + u * s * n := by dsimp [a, b]; rw [hu]; ring
  have hs : b ≤ a * q := by
    calc
      b ≤ (q + s) * q * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul_right q (by omega))
      _ = a * q := by dsimp [a]; ring
  have hk₂ : k - 2 = s + 1 := by omega
  have hk₃ : k - 3 = s := by omega
  have hfree : NoCrossing k q a b :=
    (noCrossing_iff_of_ratio_lt hq hlo hhi (by omega) hs).2 (by
      rw [hk₂, hk₃]; exact le_of_eq (by dsimp [a, b]; ring))
  have hsum := sum_maxCard_le (by omega : 1 < l) (by omega : 0 < q)
    (by omega : a ≤ b) hs (hfree.of_le_length (by omega) hl) J
  rw [show b - a = u * s * n by omega] at hsum
  simpa only [show q - 1 = u by omega, hk₂, hk₃] using hsum

/-- Independent extremizers at every consecutive dyadic length fit in the
translate of the blocks `(3*n*2^j, 4*n*2^j]` whenever `k ≥ 4`. -/
theorem dyadic_sum_maxCard_le {k : ℕ} (hk : 4 ≤ k) (n J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), Set.IsAPOfLengthFree.maxCard k (n * 2 ^ j) ≤
      Set.IsAPOfLengthFree.maxCard k (4 * n * 2 ^ J - 3 * n) := by
  simpa only [show 2 - 1 = 1 by decide, show 4 - 3 = 1 by decide,
    show 4 - 2 = 2 by decide, show 2 * 2 = 4 by decide,
    show 2 + 1 = 3 by decide, Nat.one_mul] using
    sum_maxCard_at_ratio_threshold (q := 2) (k := 4) (by decide) (by decide) (by decide) hk n J

end Erdos142Packing
