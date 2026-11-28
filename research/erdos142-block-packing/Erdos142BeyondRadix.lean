import Erdos142BlockPacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Arithmetic progressions longer than the ratio between successive scales

For the intervals `(a*q^j,b*q^j]` the sharp thresholds at lengths `q+1` and
`q+2` are `2*b ≤ q*a` and `(2*q-1)*b ≤ q^2*a`. A sufficient criterion for
arbitrary ordered interval families separates the two roles of the gaps.
-/

namespace Erdos142Packing

/-- A progression in a family of open-left, closed-right intervals lies in a
single interval under two gap estimates. Starting at term `m`, the ratio of
successive terms is at most `(m+1)/m`. The last `r` steps in the final interval
then rule out an earlier entry from any other interval. -/
theorem interval_family_confinement {ι : Type*} [LinearOrder ι]
    (lower upper : ι → ℕ) {m r : ℕ} (hm : 0 < m)
    (separation : ∀ i j, i < j → (m + 1) * upper i ≤ m * lower j)
    (width : ∀ i j, i < j → upper j + r * upper i ≤ (r + 1) * lower j)
    (x d : ℕ) (label : ℕ → ι)
    (mem : ∀ i < m + r + 1, lower (label i) < x + i * d ∧ x + i * d ≤ upper (label i)) :
    ∀ i < m + r + 1, label i = label 0 := by
  have disjoint {u v : ι} (huv : u < v) : upper u ≤ lower v := by
    apply Nat.le_of_mul_le_mul_left _ hm
    exact (Nat.mul_le_mul_right _ (Nat.le_succ m)).trans (separation u v huv)
  have ordered {i j : ℕ} (hij : i ≤ j) (hj : j < m + r + 1) : label i ≤ label j := by
    apply le_of_not_gt
    intro h
    have hlast := (mem j hj).2
    have hfirst := (mem i (by omega)).1
    have hstep := Nat.mul_le_mul_right d hij
    have := disjoint h
    omega
  have tail (t : ℕ) (ht : t ≤ r) : label (m + t) = label m := by
    induction t with
    | zero => simp
    | succ t ih =>
      let i := m + t
      have hi : i + 1 < m + r + 1 := by dsimp [i]; omega
      have ratio : m * (x + (i + 1) * d) ≤ (m + 1) * (x + i * d) := by
        have hmd := Nat.mul_le_mul_right d (show m ≤ i by dsimp [i]; omega)
        rw [Nat.add_one_mul i, Nat.add_one_mul m, ← Nat.add_assoc, Nat.mul_add]
        omega
      have eq : label (i + 1) = label i := by
        apply le_antisymm _ (ordered (Nat.le_succ i) hi)
        apply le_of_not_gt
        intro h
        have left := Nat.mul_le_mul_left (m + 1) (mem i (by omega)).2
        have right := Nat.mul_lt_mul_of_pos_left (mem (i + 1) hi).1 hm
        exact (not_lt_of_ge ratio) ((left.trans (separation _ _ h)).trans_lt right)
      exact eq.trans (ih (by omega))
  have last := (mem (m + r) (by omega)).2
  rw [tail r le_rfl] at last
  have initial (i : ℕ) (hi : i ≤ m) : label i = label m := by
    induction hi using Nat.decreasingInduction with
    | self => rfl
    | of_succ i hi ih =>
      apply le_antisymm (ordered hi.le (by omega))
      apply le_of_not_gt
      intro h
      have hwidth := width _ _ h
      have hin := (mem (i + 1) (by omega)).1
      rw [ih] at hin
      have before := (mem i (by omega)).2
      have span := Nat.mul_le_mul_right d (show i + 1 + r ≤ m + r by omega)
      rw [Nat.add_mul] at span
      rw [Nat.add_one_mul i] at hin span
      have scaled := Nat.mul_le_mul_left r (show lower (label m) ≤ upper (label i) + d by omega)
      rw [Nat.mul_add] at scaled
      rw [Nat.add_one_mul] at hwidth
      omega
  intro i hi
  apply Eq.trans _ (initial 0 (Nat.zero_le _)).symm
  by_cases h : i ≤ m
  · exact initial i h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ i)
    exact tail t (by omega)

/-- It suffices to check the ratio and the width at two consecutive scales. -/
theorem geometric_confinement {a b q m r : ℕ} (hq : 0 < q) (hm : 0 < m)
    (separation : (m + 1) * b ≤ m * (a * q))
    (width : b * q + r * b ≤ (r + 1) * (a * q)) : NoCrossing (m + r + 1) q a b := by
  intro x d label _ mem
  apply interval_family_confinement (fun j => a * q ^ j) (fun j => b * q ^ j)
    hm _ _ x d label mem
  · intro i j hij
    cases j with
    | zero => omega
    | succ j =>
      have hpow := Nat.pow_le_pow_right hq (show i ≤ j by omega)
      calc
        (m + 1) * (b * q ^ i) ≤ (m + 1) * (b * q ^ j) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ = ((m + 1) * b) * q ^ j := by ring
        _ ≤ (m * (a * q)) * q ^ j := Nat.mul_le_mul_right _ separation
        _ = m * (a * q ^ (j + 1)) := by rw [Nat.pow_succ']; ring
  · intro i j hij
    cases j with
    | zero => omega
    | succ j =>
      have hpow := Nat.pow_le_pow_right hq (show i ≤ j by omega)
      calc
        b * q ^ (j + 1) + r * (b * q ^ i) ≤ b * q ^ (j + 1) + r * (b * q ^ j) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)) _
        _ = (b * q + r * b) * q ^ j := by rw [Nat.pow_succ']; ring
        _ ≤ ((r + 1) * (a * q)) * q ^ j := Nat.mul_le_mul_right _ width
        _ = (r + 1) * (a * q ^ (j + 1)) := by rw [Nat.pow_succ']; ring

/-- A template `z,2z,…,kz` in the blocks allows an extra initial point.
After a dilation by `q^J`, the `i`th template point moves left by `(i-1)*b`.
The strict lower endpoint and the scale hypothesis pay for this shift. -/
theorem prepend_multiples {a b q z k : ℕ} (hab : a < b) (hz : 0 < z)
    (blocks : ℕ → ℕ) (template : ∀ i, 1 ≤ i → i ≤ k → InBlock a b q (blocks i) (i * z))
    (J : ℕ) (large : k * b < q ^ J) (hk : 1 ≤ k) :
    0 < z * q ^ J - b ∧ ∀ i ≤ k,
      InBlock a b q (if i = 0 then 0 else blocks i + J) (b + i * (z * q ^ J - b)) := by
  have hb : b < z * q ^ J := calc
    b ≤ k * b := by simpa using Nat.mul_le_mul_right b hk
    _ < q ^ J := large
    _ ≤ z * q ^ J := by simpa using Nat.mul_le_mul_right (q ^ J) hz
  let d := z * q ^ J - b
  have hd : d + b = z * q ^ J := by dsimp [d]; omega
  refine ⟨by omega, ?_⟩
  intro i hi
  by_cases h0 : i = 0
  · subst i; simpa [InBlock] using hab
  have hi' : 1 ≤ i := by omega
  obtain ⟨hl, hu⟩ := template i hi' hi
  have low := Nat.mul_le_mul_right (q ^ J) (Nat.succ_le_of_lt hl)
  have high := Nat.mul_le_mul_right (q ^ J) hu
  rw [Nat.add_one_mul] at low
  have eq : b + i * d + i * b = b + (i * z) * q ^ J := by
    rw [Nat.add_assoc, ← Nat.mul_add, hd, Nat.mul_assoc]
  have budget := Nat.mul_le_mul_right b hi
  have first : b ≤ i * b := by simpa using Nat.mul_le_mul_right b hi'
  simp only [if_neg h0, InBlock, pow_add, ← Nat.mul_assoc]
  change a * q ^ blocks i * q ^ J < b + i * d ∧ b + i * d ≤ b * q ^ blocks i * q ^ J
  constructor <;> omega

/-- Any progression of consecutive positive multiples in the geometric windows
gives a progression of one greater length crossing a block boundary. -/
theorem crossing_of_multiples {a b q z k : ℕ} (hq : 2 ≤ q) (hab : a < b) (hz : 0 < z)
    (hk : 1 ≤ k) (blocks : ℕ → ℕ)
    (template : ∀ i, 1 ≤ i → i ≤ k → InBlock a b q (blocks i) (i * z)) :
    ¬ NoCrossing (k + 1) q a b := by
  let J := k * b + 1
  have large : k * b < q ^ J := lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hq)
  obtain ⟨hd, mem⟩ := prepend_multiples hab hz blocks template J large hk
  intro confined
  have he := confined b (z * q ^ J - b) (fun i => if i = 0 then 0 else blocks i + J) hd
    (fun i hi => mem i (by omega)) 1 (by omega)
  simp [J] at he

private theorem crosses_at_succ {a b q : ℕ} (hq : 2 ≤ q) (hab : a < b)
    (wide : a * q < 2 * b) : ¬ NoCrossing (q + 1) q a b := by
  apply crossing_of_multiples (z := b) hq hab (by omega) (by omega) (fun i => if i = 1 then 0 else 1)
  intro i hi hq'
  by_cases h : i = 1
  · subst i; simpa [InBlock] using hab
  · simp only [if_neg h, InBlock, pow_one]
    have hlow := Nat.mul_le_mul_right b (show 2 ≤ i by omega)
    exact ⟨wide.trans_le hlow, (Nat.mul_le_mul_right b hq').trans_eq (Nat.mul_comm q b)⟩

/-- The sharp threshold when the length is one more than the radix. -/
theorem noCrossing_radix_add_one_iff {a b q : ℕ} (hq : 2 ≤ q) (hab : a < b) :
    NoCrossing (q + 1) q a b ↔ 2 * b ≤ a * q := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun wide => crosses_at_succ hq hab wide h)
  · intro sep
    have hq' : q - 1 + 1 = q := by omega
    have width : b * q + (q - 1) * b ≤ (q - 1 + 1) * (a * q) := by
      rw [hq']
      calc
        _ ≤ b * q + q * b := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
        _ = q * (2 * b) := by ring
        _ ≤ q * (a * q) := Nat.mul_le_mul_left _ sep
    have h := geometric_confinement (m := 1) (r := q - 1) (a := a) (q := q) (by omega)
      (by decide) (by simpa only [Nat.one_mul] using sep) width
    simpa only [show 1 + (q - 1) + 1 = q + 1 by omega] using h

/-- Once `(2*q-1)*b > q^2*a`, the progression starting at `b` with step
`(q-1)*b` visits blocks zero, one, and two, and ends at the right edge of block two. -/
private theorem crosses_at_add_two {a b q : ℕ} (hq : 2 ≤ q) (hab : a < b)
    (wide : q ^ 2 * a < (2 * q - 1) * b) : ¬ NoCrossing (q + 2) q a b := by
  let d := (q - 1) * b
  have hd : 0 < d := Nat.mul_pos (by omega) (by omega)
  have next : b + d = q * b := by
    change b + (q - 1) * b = q * b
    rw [Nat.add_comm b, ← Nat.add_one_mul, show q - 1 + 1 = q by omega]
  have third : b + 2 * d = (2 * q - 1) * b := by
    rw [show 2 * q - 1 = (q - 1) + (q - 1) + 1 by omega]
    simp only [Nat.add_mul, Nat.one_mul, d]
    omega
  have last : b + (q + 1) * d = q ^ 2 * b := by
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
    simp only [d, hp, show 1 + p - 1 = p by omega]
    ring
  let label (i : ℕ) := if i = 0 then 0 else if i = 1 then 1 else 2
  have mem (i : ℕ) (hi : i < q + 2) : InBlock a b q (label i) (b + i * d) := by
    by_cases h0 : i = 0
    · subst i; simpa [label, InBlock] using hab
    by_cases h1 : i = 1
    · subst i
      change a * q ^ 1 < b + 1 * d ∧ b + 1 * d ≤ b * q ^ 1
      rw [pow_one, Nat.one_mul, next, Nat.mul_comm q b]
      exact ⟨Nat.mul_lt_mul_of_pos_right hab (by omega), le_rfl⟩
    · simp only [label, if_neg h0, if_neg h1, InBlock]
      have hmin := Nat.mul_le_mul_right d (show 2 ≤ i by omega)
      have hmax := Nat.mul_le_mul_right d (show i ≤ q + 1 by omega)
      rw [Nat.mul_comm (q ^ 2) a, ← third] at wide
      rw [Nat.mul_comm (q ^ 2) b] at last
      omega
  intro confined
  have hc := confined b d label hd mem 1 (by omega)
  simp [label] at hc

/-- The sharp threshold when the length is two more than the radix. -/
theorem noCrossing_radix_add_two_iff {a b q : ℕ} (hq : 2 ≤ q) (hab : a < b) :
    NoCrossing (q + 2) q a b ↔ (2 * q - 1) * b ≤ q ^ 2 * a := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun wide => crosses_at_add_two hq hab wide h)
  · intro h
    have sep : 3 * b ≤ 2 * (a * q) := by
      apply Nat.le_of_mul_le_mul_left (c := q) _ (by omega)
      calc
        q * (3 * b) = (q * 3) * b := by ring
        _ ≤ (2 * (2 * q - 1)) * b := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((2 * q - 1) * b) := by ring
        _ ≤ 2 * (q ^ 2 * a) := Nat.mul_le_mul_left _ h
        _ = q * (2 * (a * q)) := by ring
    have width : b * q + (q - 1) * b ≤ (q - 1 + 1) * (a * q) := by
      calc
        _ = (2 * q - 1) * b := by rw [show 2 * q - 1 = q + (q - 1) by omega, Nat.add_mul, Nat.mul_comm q b]
        _ ≤ q ^ 2 * a := h
        _ = (q - 1 + 1) * (a * q) := by rw [show q - 1 + 1 = q by omega]; ring
    have hf := geometric_confinement (m := 2) (r := q - 1) (a := a) (q := q)
      (by omega) (by decide) sep width
    simpa only [show 2 + (q - 1) + 1 = q + 2 by omega] using hf

/-- A mixed run with `u+1` terms in one block and `v+1` in the next. Strict
room at the undilated scale is enough to absorb all integer rounding. -/
theorem crossing_of_adjacent_room {a b q u v : ℕ} (hq : 2 ≤ q) (hs : b ≤ a * q)
    (leftRoom : a + u * (a * q - b) < b)
    (rightRoom : a * q + v * (a * q - b) < b * q) :
    ¬ NoCrossing (u + v + 2) q a b := by
  let j := max u v + 1
  let P := q ^ j
  let g := a * q - b
  let d := g * P + 1
  let x := b * P - u * d
  have large : max u v < P := lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hq)
  have hu := (le_max_left u v).trans_lt large
  have hv := (le_max_right u v).trans_lt large
  have hd : 0 < d := by dsimp [d]; omega
  have fitLeft : a * P + u * d < b * P := by
    have h := Nat.mul_le_mul_right P (Nat.succ_le_of_lt leftRoom)
    change (a + u * g + 1) * P ≤ b * P at h
    rw [Nat.add_one_mul, Nat.add_mul] at h
    dsimp only [d]; rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]; omega
  have endLeft : x + u * d = b * P := by dsimp [x]; omega
  have firstRight : x + (u + 1) * d = (a * q) * P + 1 := by
    rw [Nat.add_one_mul, ← Nat.add_assoc, endLeft]
    change b * P + (g * P + 1) = _
    rw [← Nat.add_assoc, ← Nat.add_mul, show b + g = a * q by dsimp [g]; omega]
  have endRight : x + (u + 1 + v) * d ≤ (b * q) * P := by
    have h := Nat.mul_le_mul_right P (Nat.succ_le_of_lt rightRoom)
    change (a * q + v * g + 1) * P ≤ (b * q) * P at h
    rw [Nat.add_one_mul, Nat.add_mul] at h
    rw [Nat.add_mul, ← Nat.add_assoc, firstRight]
    dsimp only [d]; rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]; omega
  let label (i : ℕ) := if i ≤ u then j else j + 1
  have mem (i : ℕ) (hi : i < u + v + 2) : InBlock a b q (label i) (x + i * d) := by
    by_cases before : i ≤ u
    · simp only [InBlock, label, if_pos before]
      change a * P < x + i * d ∧ x + i * d ≤ b * P
      have step := Nat.mul_le_mul_right d before
      omega
    · simp only [InBlock, label, if_neg before, Nat.pow_succ', ← Nat.mul_assoc]
      change (a * q) * P < x + i * d ∧ x + i * d ≤ (b * q) * P
      have start := Nat.mul_le_mul_right d (show u + 1 ≤ i by omega)
      have stop := Nat.mul_le_mul_right d (show i ≤ u + 1 + v by omega)
      omega
  intro confined
  have eq := confined x d label hd mem (u + 1) (by omega)
  simp [label] at eq

/-- At length `(q+1)*t+2`, with `q ≥ t+2`, adjacent blocks give the exact
threshold for the entire infinite family. The necessity witness splits as
`t+1` terms followed by `q*t+1` terms. -/
theorem noCrossing_balanced_iff {a b q t : ℕ} (hq : t + 2 ≤ q) (hs : b ≤ a * q) :
    NoCrossing ((q + 1) * t + 2) q a b ↔ (t + 1) * b ≤ (q * t + 1) * a := by
  constructor
  · intro confined
    apply Nat.le_of_not_gt
    intro wide
    let g := a * q - b
    have split : b + g = a * q := by dsimp [g]; omega
    have leftRoom : a + t * g < b := by
      have eq : (q * t + 1) * a = t * (a * q) + a := by ring
      rw [eq, ← split, Nat.mul_add, Nat.add_one_mul] at wide
      omega
    have rightRoom : a * q + (q * t) * g < b * q := calc
      _ = q * (a + t * g) := by ring
      _ < q * b := Nat.mul_lt_mul_of_pos_left leftRoom (by omega)
      _ = b * q := Nat.mul_comm ..
    exact crossing_of_adjacent_room (by omega : 2 ≤ q) hs leftRoom rightRoom
      (by simpa only [show t + q * t + 2 = (q + 1) * t + 2 by ring] using confined)
  · intro bound
    have sep : (t + 1 + 1) * b ≤ (t + 1) * (a * q) := by
      apply Nat.le_of_mul_le_mul_left (c := t + 1) _ (by omega)
      have factors : (t + 2) * (q * t + 1) ≤ (t + 1) * (t + 1) * q := by
        calc
          _ = (t*t*q + 2*t*q) + (t+2) := by ring
          _ ≤ (t*t*q + 2*t*q) + q := Nat.add_le_add_left hq _
          _ = _ := by ring
      calc
        (t + 1) * ((t + 1 + 1) * b) = (t + 2) * ((t + 1) * b) := by ring
        _ ≤ (t + 2) * ((q * t + 1) * a) := Nat.mul_le_mul_left _ bound
        _ = ((t + 2) * (q * t + 1)) * a := by ring
        _ ≤ ((t + 1) * (t + 1) * q) * a := Nat.mul_le_mul_right _ factors
        _ = _ := by ring
    have width : b * q + q * t * b ≤ (q * t + 1) * (a * q) := calc
      _ = q * ((t + 1) * b) := by ring
      _ ≤ q * ((q * t + 1) * a) := Nat.mul_le_mul_left _ bound
      _ = _ := by ring
    rw [show (q + 1) * t + 2 = (t + 1) + q * t + 1 by ring]
    exact geometric_confinement (by omega) (by omega) sep width

/-- Four and five terms have the same sharp threshold in dyadic blocks. The
four consecutive multiples `b,2b,3b,4b` above threshold permit one extra term. -/
theorem noCrossing_dyadic_five_iff {a b : ℕ} (hab : a < b) :
    NoCrossing 5 2 a b ↔ 3 * b ≤ 4 * a := by
  constructor
  · intro confined
    apply Nat.le_of_not_gt
    intro wide
    let blocks (i : ℕ) := if i ≤ 1 then 0 else if i = 2 then 1 else 2
    have pattern (i : ℕ) (hi : 1 ≤ i) (hk : i ≤ 4) : InBlock a b 2 (blocks i) (i * b) := by
      have cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> norm_num [InBlock, blocks] <;> omega
    exact crossing_of_multiples (by decide : 2 ≤ 2) hab (by omega) (by decide : 1 ≤ 4) blocks pattern confined
  · intro bound
    have four : NoCrossing 4 2 a b :=
      (noCrossing_radix_add_two_iff (by decide : 2 ≤ 2) hab).2 (by simpa using bound)
    exact four.of_le_length (by decide) (by decide)

/-- Pack independently chosen extremizers at every dyadic scale, for any
progression length at least four. The first block is translated to start at 1. -/
theorem dyadic_packing_bound {k n : ℕ} (hk : 4 ≤ k) (hn : 0 < n) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), Set.IsAPOfLengthFree.maxCard k (n * 2 ^ j) ≤
      Set.IsAPOfLengthFree.maxCard k (4 * n * 2 ^ J - 3 * n) := by
  have four : NoCrossing 4 2 (3 * n) (4 * n) :=
    (noCrossing_radix_add_two_iff (by decide : 2 ≤ 2) (by omega : 3*n < 4*n)).2 (by omega)
  simpa only [show 4 * n - 3 * n = n by omega] using sum_maxCard_le (by omega : 1 < k)
    (by decide : 0 < 2) (by omega : 3*n ≤ 4*n) (by omega : 4*n ≤ 3*n*2)
    (four.of_le_length (by decide) hk) J

/-- Taking every `s`th block gives a geometric family with radix `q^s`. Each
local color can be reused on all the blocks in a single residue class. -/
theorem stride_class_free {a b q k s : ℕ} (hq : 0 < q) (hab : a < b) (hk : 3 ≤ k)
    (hks : k ≤ q ^ s) (hs : b ≤ a * q ^ s)
    (width : (q ^ s + (k - 2)) * b ≤ (k - 1) * (a * q ^ s))
    (S : ℕ → Set ℕ) (mem : ∀ j x, x ∈ S j → InBlock a b q j x)
    (free : ∀ j, (S j).IsAPOfLengthFree k) (p : ℕ) :
    (⋃ j, S (s * j + p)).IsAPOfLengthFree k := by
  have pos : 0 < q ^ p := Nat.pow_pos hq
  have disj : b * q ^ p ≤ (a * q ^ p) * q ^ s := calc
    _ ≤ (a * q ^ s) * q ^ p := Nat.mul_le_mul_right _ hs
    _ = _ := by ring
  have scaledWidth : (q ^ s + (k - 2)) * (b * q ^ p) ≤ (k - 1) * (a * q ^ p * q ^ s) := calc
    _ = ((q ^ s + (k - 2)) * b) * q ^ p := by ring
    _ ≤ ((k - 1) * (a * q ^ s)) * q ^ p := Nat.mul_le_mul_right _ width
    _ = _ := by ring
  have conf := (noCrossing_iff hk hks (Nat.mul_lt_mul_of_pos_right hab pos) disj).2 scaledWidth
  refine free_union_of_noCrossing (by omega : 1 < k) conf (fun j => S (s*j+p)) ?_ (fun j => free _)
  intro j x hx
  have factor (c : ℕ) : c * q ^ (s * j + p) = (c * q ^ p) * (q ^ s) ^ j := by
    rw [Nat.pow_add, Nat.pow_mul]; ring
  obtain ⟨hl, hu⟩ := mem _ _ hx
  exact ⟨(factor a) ▸ hl, (factor b) ▸ hu⟩

/-- A finite set supported on dyadic windows can reuse a local palette on
even-indexed windows and another on odd-indexed windows. Local sets may
overlap, and `c=0` is allowed (then coverage forces `A` to be empty). -/
theorem dyadic_cover_gluing {a b c : ℕ} (hab : a < b) (width : 5 * b ≤ 8 * a)
    (A : Finset ℕ) (B : ℕ → Fin c → Set ℕ)
    (localCover : ∀ x ∈ A, ∃ j color, x ∈ B j color)
    (mem : ∀ j color x, x ∈ B j color → InBlock a b 2 j x)
    (free : ∀ j color, (B j color).IsAPOfLengthFree 3) :
    ∃ C : Fin (2 * c) → Finset ℕ, Finset.univ.biUnion C = A ∧
      ∀ i, C i ⊆ A ∧ ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let band (p : Fin 2 × Fin c) : Set ℕ := ⋃ j : ℕ, B (2 * j + p.1.val) p.2
  let C (i : Fin (2 * c)) := A.filter (fun x => x ∈ band (finProdFinEquiv.symm i))
  refine ⟨C, Finset.Subset.antisymm ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp h).1
  · intro x hx
    obtain ⟨j, color, h⟩ := localCover x hx
    let p : Fin 2 × Fin c := (⟨j % 2, Nat.mod_lt _ (by decide)⟩, color)
    refine Finset.mem_biUnion.mpr ⟨finProdFinEquiv p, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    rw [Equiv.symm_apply_apply]
    apply Set.mem_iUnion.mpr
    exact ⟨j / 2, by change x ∈ B (2 * (j / 2) + j % 2) color; rwa [Nat.div_add_mod]⟩
  · intro i
    let p := finProdFinEquiv.symm i
    have hband : (band p).IsAPOfLengthFree 3 :=
      stride_class_free (q := 2) (s := 2) (by decide) hab (by decide : 3 ≤ 3)
        (by decide) (by omega) (by change 5 * b ≤ 2 * (a * 4); omega) (fun j => B j p.2)
        (fun j x => mem j p.2 x) (fun j => free j p.2) p.1.val
    refine ⟨Finset.filter_subset _ _, fun T hT => hband T (hT.trans ?_)⟩
    intro x hx
    exact (Finset.mem_filter.mp hx).2

/-- Even for very narrow dyadic windows a nonconstant triple can use three
different blocks. The distance from the first to the second block is unbounded. -/
theorem dyadic_triple_on_distinct_scales {a b : ℕ} (hab : a < b) (cutoff : ℕ) :
    ∃ J d : ℕ, cutoff < J ∧ 0 < d ∧ InBlock a b 2 0 b ∧
      InBlock a b 2 J (b + d) ∧ InBlock a b 2 (J + 1) (b + 2 * d) := by
  let blocks (i : ℕ) := if i = 1 then 0 else 1
  have template (i : ℕ) (hl : 1 ≤ i) (hu : i ≤ 2) : InBlock a b 2 (blocks i) (i * b) := by
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> norm_num [InBlock, blocks] <;> omega
  let J := max cutoff (2 * b) + 1
  have large : 2 * b < 2 ^ J :=
    lt_trans (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _)) Nat.lt_two_pow_self
  obtain ⟨hd, mem⟩ := prepend_multiples hab (by omega) blocks template J large (by decide)
  refine ⟨J, b * 2 ^ J - b, lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _), hd, ?_, ?_, ?_⟩
  · simpa [InBlock] using hab
  · simpa [blocks] using mem 1 (by decide)
  · simpa [blocks, Nat.add_comm 1 J] using mem 2 (by decide)

/-- Pigeonhole bound for a finite cover of an arbitrary set in the interval.
The covering classes can overlap. This uses the registry definition of `r_k`. -/
theorem card_le_mul_maxCard_of_cover {k N c : ℕ} (A : Finset ℕ) (C : Fin c → Finset ℕ)
    (cover : A ⊆ Finset.univ.biUnion C) (inside : ∀ i, C i ⊆ Finset.Icc 1 N)
    (free : ∀ i, ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) :
    A.card ≤ c * Set.IsAPOfLengthFree.maxCard k N := by
  calc
    _ ≤ (Finset.univ.biUnion C).card := Finset.card_le_card cover
    _ ≤ ∑ i : Fin c, (C i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin c, Set.IsAPOfLengthFree.maxCard k N := by
      apply Finset.sum_le_sum
      intro i _
      unfold Set.IsAPOfLengthFree.maxCard
      refine le_csSup ?_ ⟨C i, inside i, free i, rfl⟩
      refine ⟨(Finset.Icc 1 N).card, ?_⟩
      rintro n ⟨T, hT, _, rfl⟩
      exact Finset.card_le_card hT
    _ = _ := by simp

/-- The comparison with `r₃(N)` retains the local palette size and is
independent of the number of occupied scales. -/
theorem dyadic_local_cover_bound {a b c N : ℕ} (hab : a < b) (width : 5 * b ≤ 8 * a)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (B : ℕ → Fin c → Set ℕ)
    (localCover : ∀ x ∈ A, ∃ j color, x ∈ B j color)
    (mem : ∀ j color x, x ∈ B j color → InBlock a b 2 j x)
    (free : ∀ j color, (B j color).IsAPOfLengthFree 3) :
    A.card ≤ (2 * c) * Set.IsAPOfLengthFree.maxCard 3 N := by
  obtain ⟨C, heq, hC⟩ := dyadic_cover_gluing hab width A B localCover mem free
  exact card_le_mul_maxCard_of_cover A C heq.ge (fun i => (hC i).1.trans hA) (fun i => (hC i).2)

end Erdos142Packing
