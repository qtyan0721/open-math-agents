import Erdos142AllLengths
import FormalConjectures.ErdosProblems.«142»

/-!
# Axiom and boundary checks for the Erdős 142 packing lemmas

The examples use the extremal function from the upstream problem statement.
-/

#print axioms Erdos142Packing.noCrossing_iff
#print axioms Erdos142Packing.NoCrossing.of_le_length
#print axioms Erdos142Packing.free_union_of_noCrossing
#print axioms Erdos142Packing.sum_maxCard_le
#print axioms Erdos142Packing.four_scale_bound
#print axioms Erdos142Packing.seven_mul_bound

-- Type-check the finite bounds using the notation from the upstream problem statement.
example (k n : ℕ) (hk : 4 ≤ k) :
    Erdos142.r k n + Erdos142.r k (4 * n) ≤ Erdos142.r k (7 * n) :=
  Erdos142Packing.seven_mul_bound hk

-- These are the fixed windows used in the lower variant's reduction R2.H2.
example (k : ℕ) (hk : 3 ≤ k) : Erdos142Packing.NoCrossing k 4 4 5 :=
  ((Erdos142Packing.noCrossing_iff (k := 3) (q := 4) (a := 4) (b := 5)
    (by decide) (by decide) (by decide) (by decide)).2 (by decide)).of_le_length (by decide) hk

-- Right-closed blocks at the sharp threshold and just beyond it.
example : Erdos142Packing.NoCrossing 3 4 5 8 :=
  (Erdos142Packing.noCrossing_iff (by decide) (by decide) (by decide) (by decide)).2 (by decide)
example : ¬ Erdos142Packing.NoCrossing 3 4 1 2 := by
  rw [Erdos142Packing.noCrossing_iff (by decide) (by decide) (by decide) (by decide)]
  decide

-- Dropping q ≥ k can invalidate the criterion. The points 4, 16 and 28 are in
-- blocks 0, 2 and 3, although the numerical threshold holds for k=3 and q=2.
example : ¬ Erdos142Packing.NoCrossing 3 2 3 4 := by
  intro h
  let label (i : ℕ) := if i = 0 then 0 else if i = 1 then 2 else 3
  have hm (i : ℕ) (hi : i < 3) : Erdos142Packing.InBlock 3 4 2 (label i) (4 + i * 12) := by
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> unfold Erdos142Packing.InBlock <;> decide
  have he := h 4 12 label (by decide) hm 1 (by decide)
  simp [label] at he

#print axioms Erdos142Packing.mixedRun_iff
#print axioms Erdos142Packing.two_interval_bound
#print axioms Erdos142Packing.seven_mul_sub_one_bound
#print axioms Erdos142Packing.crossing_at_shorter_gap

example (k n : ℕ) (hk : 4 ≤ k) :
    Erdos142.r k n + Erdos142.r k (4 * n) ≤ Erdos142.r k (7 * n - 1) :=
  Erdos142Packing.seven_mul_sub_one_bound hk

#print axioms Erdos142Packing.InBlock.index_mono
#print axioms Erdos142Packing.noCrossing_of_capacities
#print axioms Erdos142Packing.noCrossing_iff_of_ratio_lt
#print axioms Erdos142Packing.sum_maxCard_at_ratio_threshold
#print axioms Erdos142Packing.dyadic_sum_maxCard_le

-- Equality in the dyadic four-term criterion and at the upper edge k = 2*q.
example : Erdos142Packing.NoCrossing 4 2 3 4 :=
  (Erdos142Packing.noCrossing_iff_of_ratio_lt (by decide) (by decide) (by decide)
    (by decide) (by decide)).2 (by decide)
example : Erdos142Packing.NoCrossing 6 3 1 2 :=
  (Erdos142Packing.noCrossing_iff_of_ratio_lt (by decide) (by decide) (by decide)
    (by decide) (by decide)).2 (by decide)

-- Immediately beyond the theorem's range the same equality can allow a crossing.
-- The five terms 3, 24, 45, 66, 87 have block indices 0, 3, 4, 5, 5.
example : (2 + (5 - 3)) * 3 = (5 - 2) * (2 * 2) ∧ ¬ Erdos142Packing.NoCrossing 5 2 2 3 := by
  refine ⟨by decide, ?_⟩
  intro h
  let label (i : ℕ) := if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 4 else 5
  have hm (i : ℕ) (hi : i < 5) : Erdos142Packing.InBlock 2 3 2 (label i) (3 + i * 21) := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> unfold Erdos142Packing.InBlock <;> decide
  have he := h 3 21 label (by decide) hm 1 (by decide)
  simp [label] at he

example (k n J : ℕ) (hk : 4 ≤ k) :
    ∑ j ∈ Finset.range (J + 1), Erdos142.r k (n * 2 ^ j) ≤ Erdos142.r k ((4 * 2 ^ J - 3) * n) := by
  rw [Nat.mul_sub_right_distrib, Nat.mul_right_comm 4 (2 ^ J) n]
  exact Erdos142Packing.dyadic_sum_maxCard_le hk n J

#print axioms Erdos142Packing.noCrossing_iff_all_lengths
#print axioms Erdos142Packing.noCrossing_iff_gt_max_length
#print axioms Erdos142Packing.sharp_crossing_length
#print axioms Erdos142Packing.sum_maxCard_at_all_lengths_threshold
#print axioms Erdos142Packing.dyadic_six_sum_maxCard_le

-- The five-term witness above attains the exact maximum.
example : ¬ Erdos142Packing.NoCrossing 5 2 2 3 ∧ Erdos142Packing.NoCrossing 6 2 2 3 :=
  Erdos142Packing.sharp_crossing_length (q := 2) (a := 2) (b := 3) (by decide) (by decide) (by decide)

-- The same formula detects a much longer crossing and the first confined length.
example : ¬ Erdos142Packing.NoCrossing 23 3 3 8 ∧ Erdos142Packing.NoCrossing 24 3 3 8 :=
  Erdos142Packing.sharp_crossing_length (q := 3) (a := 3) (b := 8) (by decide) (by decide) (by decide)

-- When adjacent blocks touch, every finite length can cross a boundary.
example {k : ℕ} (hk : 2 ≤ k) : ¬ Erdos142Packing.NoCrossing k 2 1 2 := by
  rw [Erdos142Packing.noCrossing_iff_all_lengths (by decide) hk (by decide)]
  simp

-- For a fixed initial width n, 2*n is the first possible dyadic offset at length six.
example (a n : ℕ) (hs : a + n ≤ a * 2) :
    Erdos142Packing.NoCrossing 6 2 a (a + n) ↔ 2 * n ≤ a := by
  rw [Erdos142Packing.noCrossing_iff_all_lengths (by decide) (by decide) hs]
  change 1 * (a + n) ≤ 3 * (a * 2 - (a + n)) ↔ 2 * n ≤ a
  omega

example (k n J : ℕ) (hk : 6 ≤ k) :
    ∑ j ∈ Finset.range (J + 1), Erdos142.r k (n * 2 ^ j) ≤ Erdos142.r k ((3 * 2 ^ J - 2) * n) := by
  rw [Nat.mul_sub_right_distrib, Nat.mul_right_comm 3 (2 ^ J) n]
  exact Erdos142Packing.dyadic_six_sum_maxCard_le hk n J
