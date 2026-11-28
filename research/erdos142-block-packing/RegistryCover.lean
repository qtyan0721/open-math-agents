import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1
import Erdos142DyadicCovers

/-! # The exact dense-cover step and a uniform local palette budget -/

namespace Erdos142Packing

open Filter

/-- A common palette bound may depend on the ambient size and the set.
Each shell may choose its own covering classes. The cost uses the density of
the full set, as in the registered question. -/
def ShellCoverBudget : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 → N < S.card ^ 2 →
    ∃ (c : ℕ) (B : ℕ → Fin c → Set ℕ), 0 < c ∧
      (∀ j x, x ∈ S → InBlock 2 4 2 j x → ∃ i, x ∈ B j i) ∧
      (∀ j i, (B j i).IsAPOfLengthFree 3) ∧ (c : ℝ) ^ 2 * S.card ≤ K * N

/-- The registered dense-cover target is equivalent to the local budget.
Its reverse implication costs at most a factor of 25 in the squared palette. -/
theorem registry_dense_cover_iff_shell_budget :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H1 ↔ ShellCoverBudget := by
  constructor
  · rintro ⟨D, hD, globalCover⟩
    refine ⟨D ^ 3, pow_nonneg (by linarith) _, ?_⟩
    filter_upwards [globalCover] with N hN
    intro S hS four dense
    obtain ⟨q, C, covered, valid, cost⟩ := hN S hS four dense
    have pos : 0 < q := by
      by_contra! zero
      obtain rfl : q = 0 := by omega
      have empty : S = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨i, _, _⟩ := Finset.mem_biUnion.mp (covered hx)
        exact Fin.elim0 i
      simp [empty] at dense
    refine ⟨q, fun _ i => (C i : Set ℕ), pos, ?_, fun _ i => (valid i).2, cost⟩
    intro _ x hx _
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (covered hx)
    exact ⟨i, hi⟩
  · rintro ⟨K, hK, localBudget⟩
    refine ⟨25 * K + 2, by linarith, ?_⟩
    filter_upwards [localBudget] with N hN
    intro S hS four dense
    obtain ⟨c, B, pos, cover, free, cost⟩ := hN S hS four dense
    obtain ⟨C, eq, valid⟩ := dyadic_shell_cover S hS B cover free
    refine ⟨4 * c + 1, C, eq.ge, fun i => ⟨(valid i).1.trans hS, (valid i).2⟩, ?_⟩
    have count : ((4 * c + 1 : ℕ) : ℝ) ≤ 5 * (c : ℝ) := by
      exact_mod_cast (show 4 * c + 1 ≤ 5 * c by omega)
    have constant : 25 * K ≤ (25 * K + 2) ^ 3 := by
      nlinarith [sq_nonneg K, mul_nonneg (sq_nonneg K) hK]
    calc
      ((4 * c + 1 : ℕ) : ℝ) ^ 2 * S.card ≤ (5 * (c : ℝ)) ^ 2 * S.card := by gcongr
      _ = 25 * ((c : ℝ) ^ 2 * S.card) := by ring
      _ ≤ 25 * (K * N) := mul_le_mul_of_nonneg_left cost (by norm_num)
      _ = 25 * K * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right constant (Nat.cast_nonneg N)

-- The statement uses precisely the pinned Erdős 142 extremal function.
example (k n J : ℕ) (hk : 4 ≤ k) (hn : 0 < n) :
    ∑ j ∈ Finset.range (J + 1), Erdos142.r k (n * 2 ^ j) ≤ Erdos142.r k (4*n*2^J - 3*n) :=
  dyadic_packing_bound hk hn J

end Erdos142Packing
