import Erdos142GeometricThresholds

/-!
# Sharp confinement in geometric blocks for every progression length

The capacity bound comes from the last gap. For the converse, multiplication
by `q` preserves each residue class modulo `q-1`. This places every positive
term of a single arithmetic progression in a closed model block, at a level
depending on the term. An integer dilation and translation place the entire
progression in the prescribed half-open integer blocks.
-/

namespace Erdos142Packing

/-- A strict inequality of endpoint ratios leaves room for one common
integer dilation and an additive margin of `b` after a shift of scale. -/
private theorem exists_integer_dilation {q a b A B : ℕ} (hq : 2 ≤ q)
    (h : B * a < A * b) :
    ∃ m s : ℕ, 0 < m ∧ 0 < s ∧ a * q ^ m < A * s ∧ B * s + b ≤ b * q ^ m := by
  have hA : 0 < A := by by_contra! he; simp [show A = 0 by omega] at h
  let m := A * (B + b) + 1
  let T := q ^ m
  let s := a * T / A + 1
  have hT : m < T := Nat.lt_pow_self (by omega)
  have hroom : A * (B + b) ≤ T := by dsimp [m] at hT; omega
  have hround : A * s ≤ a * T + A := by
    dsimp only [s]
    rw [Nat.mul_add_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) A
  refine ⟨m, s, Nat.zero_lt_succ _, Nat.zero_lt_succ _,
    Nat.lt_mul_div_succ (a * T) hA, ?_⟩
  change B * s + b ≤ b * T
  apply Nat.le_of_mul_le_mul_left (c := A) _ hA
  calc
    A * (B * s + b) = B * (A * s) + A * b := by ring
    _ ≤ B * (a * T + A) + A * b := Nat.add_le_add_right (Nat.mul_le_mul_left B hround) _
    _ = (B * a) * T + A * (B + b) := by ring
    _ ≤ (B * a + 1) * T := by rw [Nat.add_one_mul]; omega
    _ ≤ (A * b) * T := Nat.mul_le_mul_right T h
    _ = A * (b * T) := Nat.mul_assoc ..

/-- Convert a closed model window at exponent `e` into an actual integer
block at level `m + (H-e)`, using the same scaling for every term. -/
private theorem embed_closed_window {q a b A B m s H e y : ℕ} (hq : 0 < q)
    (hl : a * q ^ m < A * s) (hu : B * s + b ≤ b * q ^ m)
    (he : e ≤ H) (hy₁ : A ≤ y * q ^ e) (hy₂ : y * q ^ e ≤ B) :
    InBlock a b q (m + (H - e)) (b + s * (y * q ^ H)) := by
  let P := q ^ (H - e)
  have hP : 0 < P := Nat.pow_pos hq
  have hpow : q ^ H = q ^ e * P := by
    dsimp [P]; rw [← Nat.pow_add, Nat.add_sub_of_le he]
  have hvalue : s * (y * q ^ H) = ((y * q ^ e) * s) * P := by rw [hpow]; ring
  change a * q ^ (m + (H - e)) < _ ∧ _ ≤ b * q ^ (m + (H - e))
  rw [Nat.pow_add, ← Nat.mul_assoc a, ← Nat.mul_assoc b, hvalue]
  constructor
  · change (a * q ^ m) * P < b + ((y * q ^ e) * s) * P
    calc
      (a * q ^ m) * P < (A * s) * P := Nat.mul_lt_mul_of_pos_right hl hP
      _ ≤ ((y * q ^ e) * s) * P := Nat.mul_le_mul_right P (Nat.mul_le_mul_right s hy₁)
      _ ≤ _ := by omega
  · change b + ((y * q ^ e) * s) * P ≤ (b * q ^ m) * P
    calc
      b + ((y * q ^ e) * s) * P ≤ b * P + (B * s) * P :=
        Nat.add_le_add (Nat.le_mul_of_pos_right b hP) (Nat.mul_le_mul_right P (Nat.mul_le_mul_right s hy₂))
      _ = (B * s + b) * P := by ring
      _ ≤ (b * q ^ m) * P := Nat.mul_le_mul_right P hu

/-- Scaling a term `v+i*D` by `q=D+1` changes its index to `q*i+v`. -/
private theorem grid_closed_under_scaling {q D : ℕ} (hq : q = D + 1) (v i e : ℕ) :
    ∃ j : ℕ, (v + i * D) * q ^ e = v + j * D := by
  induction e with
  | zero => exact ⟨i, by simp⟩
  | succ e ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨q * j + v, ?_⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc, hj, hq]
    ring

/-- The least power putting a positive grid point at or above `w+D` puts it
at or below `q*w`. The immediately preceding power is a grid point ≤ `w`. -/
private theorem scale_into_window {q D v t i : ℕ} (hq : q = D + 1) (hD : 0 < D)
    (hz : 0 < v + i * D) (hzmax : v + i * D ≤ q * (v + t * D)) :
    let z := v + i * D
    let w := v + t * D
    ∃ e : ℕ, e ≤ w + D ∧ w + D ≤ z * q ^ e ∧ z * q ^ e ≤ q * w ∧ (w + D ≤ z → e = 0) := by
  let z := v + i * D
  let w := v + t * D
  let A := w + D
  change ∃ e : ℕ, e ≤ A ∧ A ≤ z * q ^ e ∧ z * q ^ e ≤ q * w ∧ (A ≤ z → e = 0)
  have hbig : A ≤ z * q ^ A := by
    have h₁ : A < q ^ A := Nat.lt_pow_self (by omega)
    have h₂ := Nat.mul_le_mul_right (q ^ A) (show 1 ≤ z from hz)
    simp only [Nat.one_mul] at h₂
    omega
  have hex : ∃ e : ℕ, A ≤ z * q ^ e := ⟨A, hbig⟩
  let e := Nat.find hex
  refine ⟨e, Nat.find_min' hex hbig, Nat.find_spec hex, ?_, ?_⟩
  · cases he : e with
    | zero => simpa [z, w] using hzmax
    | succ j =>
      have hbefore : z * q ^ j < A := by
        apply Nat.lt_of_not_ge
        exact Nat.find_min hex (show j < e by omega)
      obtain ⟨h, hgrid⟩ := grid_closed_under_scaling hq v i j
      change z * q ^ j = v + h * D at hgrid
      have hle : h ≤ t := by
        by_contra! hb
        have hmul := Nat.mul_le_mul_right D (show t + 1 ≤ h by omega)
        rw [Nat.add_one_mul] at hmul
        dsimp only [A, w] at hbefore
        omega
      have hprev : z * q ^ j ≤ w := by
        rw [hgrid]; exact Nat.add_le_add_left (Nat.mul_le_mul_right D hle) v
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm q w]
      exact Nat.mul_le_mul_right q hprev
  · intro h
    exact Nat.le_zero.mp (Nat.find_min' hex (show A ≤ z * q ^ 0 by simpa using h))

/-- The progression with grid indices from zero through `t*q+v` starts at
`v` and ends exactly at `q*w`, where `w=v+t*(q-1)`. If `v=0`, translation
places its first term at the right endpoint of the original zeroth block. -/
private theorem crossing_when_wide {q D t v a b : ℕ} (hq : q = D + 1) (hD : 0 < D)
    (hwpos : 0 < v + t * D) (hbad : (q * (v + t * D)) * a < (v + t * D + D) * b) :
    ¬ NoCrossing (t * q + v + 1) q a b := by
  let w := v + t * D
  let A := w + D
  let B := q * w
  let K := t * q + v
  let z (i : ℕ) := v + i * D
  have hw : 0 < w := hwpos
  have hB : 0 < B := Nat.mul_pos (by omega) hw
  have hAB : A ≤ B := by
    change w + D ≤ q * w
    rw [hq, Nat.add_one_mul]
    have := Nat.le_mul_of_pos_right D hw
    omega
  change B * a < A * b at hbad
  have hab : a < b := by
    by_contra! hba
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul hAB hba)) hbad
  obtain ⟨m, s, hm, hs, hlow, hhigh⟩ := exists_integer_dilation (q := q) (by omega) hbad
  have hend : z K = B := by dsimp only [z, K, B, w]; rw [hq]; ring
  have norm (i : ℕ) (hi : i ≤ K) (hz : 0 < z i) :
      ∃ e : ℕ, e ≤ A ∧ A ≤ z i * q ^ e ∧ z i * q ^ e ≤ B ∧ (A ≤ z i → e = 0) := by
    have htop : z i ≤ B := hend ▸ Nat.add_le_add_left (Nat.mul_le_mul_right D hi) v
    exact scale_into_window hq hD hz htop
  choose! e he hmin hmax hzero using norm
  let label (i : ℕ) := if z i = 0 then 0 else m + (A - e i)
  let x := b + s * (v * q ^ A)
  let d := s * (D * q ^ A)
  have hd : 0 < d := Nat.mul_pos hs (Nat.mul_pos hD (Nat.pow_pos (by omega)))
  have hterm (i : ℕ) : x + i * d = b + s * (z i * q ^ A) := by dsimp only [x, d, z]; ring
  have hmem (i : ℕ) (hi : i < K + 1) : InBlock a b q (label i) (x + i * d) := by
    rw [hterm]
    by_cases hz : z i = 0
    · simpa [label, hz, InBlock] using (show a < b ∧ b ≤ b from ⟨hab, le_rfl⟩)
    · simp only [label, if_neg hz]
      exact embed_closed_window (by omega) hlow hhigh (he i (by omega) (by omega))
        (hmin i (by omega) (by omega)) (hmax i (by omega) (by omega))
  have hstart : label 0 < m + A := by
    by_cases hz : z 0 = 0
    · simp only [label, if_pos hz]; omega
    have hsmall : z 0 < A := by
      dsimp only [z, A, w]; simp only [Nat.zero_mul, Nat.add_zero]; omega
    have hl := hmin 0 (by omega) (by omega)
    have hn : e 0 ≠ 0 := by
      intro hz₀
      rw [hz₀, Nat.pow_zero, Nat.mul_one] at hl
      omega
    have := he 0 (by omega) (by omega)
    simp only [label, if_neg hz]; omega
  have hlast : label K = m + A := by
    have hp : 0 < z K := hend ▸ hB
    have h₀ := hzero K le_rfl hp (hend ▸ hAB)
    simp [label, Nat.ne_of_gt hp, h₀]
  intro h
  have hequal := h x d label hd hmem K (by omega)
  omega

/-- Complete geometric-block criterion. The quotient is the floor of
`k*(q-1)/q`; equality is included. The endpoints may be equal, in which
case the windows are empty. -/
theorem noCrossing_iff_all_lengths {q k a b : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hs : b ≤ a * q) :
    NoCrossing k q a b ↔ (q - 1) * b ≤ (k * (q - 1) / q) * (a * q - b) := by
  let D := q - 1
  let t := (k - 1) / q
  let v := (k - 1) % q
  let w := v + t * D
  let g := a * q - b
  have hqD : q = D + 1 := by dsimp [D]; omega
  have hD : 0 < D := by omega
  have hv : v ≤ D := by have := Nat.mod_lt (k - 1) (show 0 < q by omega); dsimp [v, D]; omega
  have hlen : k = t * q + v + 1 := by
    have h := Nat.div_add_mod (k - 1) q
    change q * t + v = k - 1 at h
    rw [Nat.mul_comm q t] at h
    omega
  have hcount : k = t + 1 + w := by
    calc
      k = t * q + v + 1 := hlen
      _ = t + 1 + w := by dsimp only [w]; rw [hqD]; ring
  have hw : 0 < w := by
    have ht : t < k - 1 := Nat.div_lt_self (by omega) (by omega)
    omega
  have hweight : k * D / q = w := by
    have hidentity : k * D + v = w * q + D := by
      rw [hlen]; dsimp only [w]; rw [hqD]; ring
    apply Nat.div_eq_of_lt_le (by omega)
    rw [Nat.add_one_mul]; omega
  have hsplit : a * q = b + g := by dsimp [g]; omega
  change NoCrossing k q a b ↔ D * b ≤ (k * D / q) * g
  rw [hweight]
  constructor
  · intro h
    by_contra! bad
    have hbad : (q * w) * a < (w + D) * b := by
      calc
        (q * w) * a = w * (a * q) := by ring
        _ = w * b + w * g := by rw [hsplit, Nat.mul_add]
        _ < w * b + D * b := Nat.add_lt_add_left bad _
        _ = (w + D) * b := by ring
    rw [hlen] at h
    exact crossing_when_wide hqD hD hw hbad h
  · intro h
    have hleft : b ≤ (t + 1) * g := by
      apply Nat.le_of_mul_le_mul_left (c := D) _ hD
      calc
        D * b ≤ w * g := h
        _ ≤ ((t + 1) * D) * g := Nat.mul_le_mul_right g (by dsimp only [w]; rw [Nat.add_one_mul]; omega)
        _ = D * ((t + 1) * g) := by ring
    have hright : b * q ≤ a * q + (w - 1) * g := by
      have hprod : w * g = (w - 1) * g + g := by
        conv_lhs => rw [show w = (w - 1) + 1 by omega, Nat.add_one_mul]
      calc
        b * q = b + D * b := by rw [hqD]; ring
        _ ≤ b + w * g := Nat.add_le_add_left h _
        _ = a * q + (w - 1) * g := by rw [hsplit, hprod]; omega
    rw [show k = (t + 1) + (w - 1) + 1 by omega]
    exact noCrossing_of_capacities (by omega) hs hleft hright

/-- In the positive-gap case, write `H = ((q-1)*b-1)/(a*q-b)`.
Confinement holds precisely for lengths greater than `1+H+H/(q-1)`. -/
theorem noCrossing_iff_gt_max_length {q k a b : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hb : 0 < b) (hgap : b < a * q) :
    let H := ((q - 1) * b - 1) / (a * q - b)
    NoCrossing k q a b ↔ 1 + H + H / (q - 1) < k := by
  let D := q - 1
  let g := a * q - b
  let H := (D * b - 1) / g
  have hqD : q = D + 1 := by dsimp [D]; omega
  have hD : 0 < D := by omega
  have hg : 0 < g := Nat.sub_pos_of_lt hgap
  have hp : 0 < D * b := Nat.mul_pos hD hb
  have hprod : 0 < (H + 1) * q := Nat.mul_pos (Nat.zero_lt_succ _) (by omega)
  change NoCrossing k q a b ↔ 1 + H + H / D < k
  rw [noCrossing_iff_all_lengths hq hk hgap.le]
  change D * b ≤ k * D / q * g ↔ _
  calc
    D * b ≤ k * D / q * g ↔ H < k * D / q := by
      dsimp only [H]; rw [Nat.div_lt_iff_lt_mul hg]; omega
    _ ↔ (H + 1) * q ≤ k * D := Nat.le_div_iff_mul_le (by omega)
    _ ↔ ((H + 1) * q - 1) / D < k := by rw [Nat.div_lt_iff_lt_mul hD]; omega
    _ ↔ 1 + H + H / D < k := by
      have he : (H + 1) * q - 1 = H + (H + 1) * D := by
        rw [hqD, show (H + 1) * (D + 1) = H + (H + 1) * D + 1 by ring, Nat.add_sub_cancel]
      rw [he, Nat.add_mul_div_right _ _ hD]
      omega

/-- For nonempty strictly separated blocks, the computed maximum is attained
by a crossing progression and the very next length is confined. -/
theorem sharp_crossing_length {q a b : ℕ} (hq : 2 ≤ q) (hab : a < b) (hgap : b < a * q) :
    let H := ((q - 1) * b - 1) / (a * q - b)
    let M := 1 + H + H / (q - 1)
    ¬ NoCrossing M q a b ∧ NoCrossing (M + 1) q a b := by
  let D := q - 1
  let H := (D * b - 1) / (a * q - b)
  let M := 1 + H + H / D
  have hqD : q = D + 1 := by dsimp [D]; omega
  have hlen : 1 ≤ H := by
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hgap)).2
    have hlt := Nat.mul_lt_mul_of_pos_right hab (show 0 < q by omega)
    have he : b * q = D * b + b := by rw [hqD]; ring
    rw [Nat.one_mul]
    omega
  have hM : 2 ≤ M :=
    (Nat.add_le_add_left hlen 1).trans (Nat.le_add_right _ _)
  change ¬ NoCrossing M q a b ∧ NoCrossing (M + 1) q a b
  have hm₀ : NoCrossing M q a b ↔ M < M :=
    noCrossing_iff_gt_max_length hq hM (by omega) hgap
  have hm₁ : NoCrossing (M + 1) q a b ↔ M < M + 1 :=
    noCrossing_iff_gt_max_length hq (by omega) (by omega) hgap
  exact ⟨fun h => (Nat.lt_irrefl M) (hm₀.1 h), hm₁.2 (by omega)⟩

/-- Pack extremizers on all successive geometric scales using the equality
case of the all-length criterion. Longer progressions are also confined. -/
theorem sum_maxCard_at_all_lengths_threshold {q k l : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hl : k ≤ l) (n J : ℕ) :
    let w := k * (q - 1) / q
    ∑ j ∈ Finset.range (J + 1), Set.IsAPOfLengthFree.maxCard l ((q - 1) * (w - 1) * n * q ^ j) ≤
      Set.IsAPOfLengthFree.maxCard l (q * w * n * q ^ J - (w + (q - 1)) * n) := by
  let D := q - 1
  let w := k * D / q
  let a := (w + D) * n
  let b := q * w * n
  have hqD : q = D + 1 := by dsimp [D]; omega
  have hw : 1 ≤ w := by
    apply (Nat.le_div_iff_mul_le (show 0 < q by omega)).2
    have := Nat.mul_le_mul_right D hk
    rw [Nat.one_mul]; omega
  have hgap : a * q = b + D * q * n := by dsimp only [a, b]; ring
  have hwidth : b = a + D * (w - 1) * n := by
    obtain ⟨u, hu⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
    dsimp only [a, b]; rw [hu, hqD, show u + 1 - 1 = u by omega]; ring
  have hs : b ≤ a * q := by omega
  have hfree : NoCrossing k q a b := (noCrossing_iff_all_lengths hq hk hs).2 (by
    change D * b ≤ w * (a * q - b)
    rw [show a * q - b = D * q * n by omega]
    exact le_of_eq (by dsimp only [b]; ring))
  have hsum := sum_maxCard_le (by omega : 1 < l) (by omega : 0 < q)
    (by omega : a ≤ b) hs (hfree.of_le_length hk hl) J
  rw [show b - a = D * (w - 1) * n by omega] at hsum
  exact hsum

/-- The sharp six-term dyadic windows `(2*n*2^j,3*n*2^j]` allow independently
chosen extremizers of lengths `n, 2*n, ..., 2^J*n` in ambient length `(3*2^J-2)*n`. -/
theorem dyadic_six_sum_maxCard_le {k : ℕ} (hk : 6 ≤ k) (n J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), Set.IsAPOfLengthFree.maxCard k (n * 2 ^ j) ≤
      Set.IsAPOfLengthFree.maxCard k (3 * n * 2 ^ J - 2 * n) := by
  have hs : 3 * n ≤ 2 * n * 2 := by omega
  have h₆ : NoCrossing 6 2 (2 * n) (3 * n) := (noCrossing_iff_all_lengths (by decide)
    (by decide) hs).2 (by change 1 * (3 * n) ≤ 3 * (2 * n * 2 - 3 * n); omega)
  simpa only [show 3 * n - 2 * n = n by omega] using
    sum_maxCard_le (by omega : 1 < k) (by decide : 0 < 2) (by omega : 2 * n ≤ 3 * n)
      hs (h₆.of_le_length (by decide) hk) J

end Erdos142Packing
