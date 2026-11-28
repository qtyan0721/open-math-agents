import Erdos142BeyondRadix
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-! # Reusing a palette across all dyadic shells -/

namespace Erdos142Packing

private theorem exists_dyadic_shell (x : ℕ) (hx : 2 < x) :
    ∃ j : ℕ, 2 * 2 ^ j < x ∧ x ≤ 4 * 2 ^ j := by
  have exists_upper : ∃ j : ℕ, x ≤ 4 * 2 ^ j := by
    refine ⟨x, ?_⟩
    have := Nat.lt_two_pow_self (n := x)
    omega
  let j := Nat.find exists_upper
  refine ⟨j, ?_, Nat.find_spec exists_upper⟩
  cases hj : j with
  | zero => simpa using hx
  | succ i =>
    have prev := Nat.find_min exists_upper (show i < j by omega)
    rw [Nat.pow_succ]
    omega

/-- A common bound of `c` three-progression-free colors on each full shell
`(2*2^j,4*2^j]` gives `4*c+1` colors on the whole positive finite set.
The four palettes distinguish lower/upper half-shells and even/odd indices.
The last class is reserved for the first two positive integers. -/
theorem dyadic_shell_cover {N c : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (B : ℕ → Fin c → Set ℕ)
    (localCover : ∀ j x, x ∈ A → InBlock 2 4 2 j x → ∃ i, x ∈ B j i)
    (free : ∀ j i, (B j i).IsAPOfLengthFree 3) :
    ∃ C : Fin (4 * c + 1) → Finset ℕ, Finset.univ.biUnion C = A ∧
      ∀ i, C i ⊆ A ∧ ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let Index := Fin 2 × Fin 2 × Fin c
  let e : Option Index ≃ Fin (4 * c + 1) := Fintype.equivFinOfCardEq (by
    simp [Index, Fintype.card_option, Fintype.card_prod]
    omega)
  let slice (h : Fin 2) (j : ℕ) (color : Fin c) : Set ℕ :=
    B j color ∩ {x | InBlock (2 + h.val) (3 + h.val) 2 j x}
  let piece : Option Index → Set ℕ
    | none => {1, 2}
    | some p => ⋃ t : ℕ, slice p.1 (2 * t + p.2.1.val) p.2.2
  let C (i : Fin (4 * c + 1)) := A.filter (fun x => x ∈ piece (e.symm i))
  have small : ({1, 2} : Set ℕ).IsAPOfLengthFree 3 := by
    intro T hT prog
    have limit : T.encard ≤ ({1, 2} : Set ℕ).encard := Set.encard_mono hT
    change ENat.card T ≤ _ at limit
    rw [prog.card] at limit
    rw [Set.encard_pair (by decide : (1 : ℕ) ≠ 2)] at limit
    exact False.elim ((by decide : ¬ (3 : ℕ∞) ≤ 2) limit)
  have valid (index : Option Index) : (piece index).IsAPOfLengthFree 3 := by
    cases index with
    | none => exact small
    | some p =>
      apply stride_class_free (q := 2) (s := 2)
        (a := 2 + p.1.val) (b := 3 + p.1.val) (by decide) (by omega)
        (by decide : 3 ≤ 3) (by decide) (by omega)
        (by change 5 * (3 + p.1.val) ≤ 2 * ((2 + p.1.val) * 4); omega)
        (fun j => slice p.1 j p.2.2) _ _ p.2.1.val
      · exact fun _ _ hx => hx.2
      · exact fun j T hT => free j p.2.2 T (fun x hx => (hT hx).1)
  have covered (x : ℕ) (hx : x ∈ A) : ∃ i, x ∈ piece i := by
    have pos := (Finset.mem_Icc.mp (hA hx)).1
    by_cases small_x : x ≤ 2
    · exact ⟨none, by change x ∈ ({1, 2} : Set ℕ); simp; omega⟩
    obtain ⟨j, lo, hi⟩ := exists_dyadic_shell x (by omega)
    obtain ⟨color, inColor⟩ := localCover j x hx ⟨lo, hi⟩
    let parity : Fin 2 := ⟨j % 2, Nat.mod_lt _ (by decide)⟩
    have subband : ∃ h : Fin 2, InBlock (2 + h.val) (3 + h.val) 2 j x := by
      by_cases lower : x ≤ 3 * 2 ^ j
      · exact ⟨0, lo, lower⟩
      · exact ⟨1, by change 3 * 2 ^ j < x; omega, hi⟩
    obtain ⟨h, inBand⟩ := subband
    refine ⟨some (h, parity, color), Set.mem_iUnion.mpr ⟨j / 2, ?_⟩⟩
    change x ∈ slice h (2 * (j / 2) + j % 2) color
    rw [Nat.div_add_mod]
    exact ⟨inColor, inBand⟩
  refine ⟨C, Finset.Subset.antisymm ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1
  · intro x hx
    obtain ⟨index, hi⟩ := covered x hx
    exact Finset.mem_biUnion.mpr ⟨e index, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨hx, by simpa only [Equiv.symm_apply_apply] using hi⟩⟩
  · intro i
    exact ⟨Finset.filter_subset _ _, fun T hT => valid _ T
      (fun x hx => (Finset.mem_filter.mp (hT hx)).2)⟩

/-- A square-root-density budget on the common local palette passes to the
global cover with an absolute factor of 25, including the two initial points. -/
theorem dyadic_shell_cover_cost {N c M : ℕ} (hc : 0 < c) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (B : ℕ → Fin c → Set ℕ)
    (localCover : ∀ j x, x ∈ A → InBlock 2 4 2 j x → ∃ i, x ∈ B j i)
    (free : ∀ j i, (B j i).IsAPOfLengthFree 3) (localCost : c ^ 2 * A.card ≤ M) :
    ∃ (q : ℕ) (C : Fin q → Finset ℕ), Finset.univ.biUnion C = A ∧
      (∀ i, C i ⊆ A ∧ ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      q ^ 2 * A.card ≤ 25 * M := by
  obtain ⟨C, cover, valid⟩ := dyadic_shell_cover A hA B localCover free
  refine ⟨4 * c + 1, C, cover, valid, ?_⟩
  calc
    (4 * c + 1) ^ 2 * A.card ≤ (5 * c) ^ 2 * A.card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 25 * (c ^ 2 * A.card) := by ring
    _ ≤ 25 * M := Nat.mul_le_mul_left _ localCost

end Erdos142Packing
