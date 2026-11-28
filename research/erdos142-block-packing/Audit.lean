import Erdos142BlockPacking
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
