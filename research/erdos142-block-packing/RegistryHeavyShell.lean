import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2
import Erdos142DyadicCovers

/-! # A single dyadic shell witnesses a large cover number and many triples -/

namespace Erdos142Packing

open scoped Classical

/-- A cover by at most the indicated number of three-term-progression-free classes. -/
def HasThreeCover (S : Finset ℕ) (c : ℕ) : Prop :=
  ∃ C : Fin c → Finset ℕ, S ⊆ Finset.univ.biUnion C ∧
    ∀ i, ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3

/-- A global obstruction yields a local obstruction on one full dyadic shell. -/
theorem uncoverable_shell {N c : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (bad : ¬ HasThreeCover S (4 * c + 1)) :
    ∃ j : ℕ, ¬ HasThreeCover (S ∩ Finset.Ioc (2 * 2 ^ j) (4 * 2 ^ j)) c := by
  classical
  by_contra! allShells
  have can (j : ℕ) := allShells j
  choose B covers frees using can
  have localCover (j x : ℕ) (hx : x ∈ S) (shell : InBlock 2 4 2 j x) :
      ∃ i, x ∈ (B j i : Set ℕ) := by
    have member := covers j (Finset.mem_inter.mpr ⟨hx, Finset.mem_Ioc.mpr shell⟩)
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp member
    exact ⟨i, hi⟩
  obtain ⟨C, cover, valid⟩ := dyadic_shell_cover S hS (fun j i => (B j i : Set ℕ)) localCover frees
  exact bad ⟨C, cover.ge, fun i => (valid i).2⟩

/-- Any obstruction to an (8k+1)-color cover contains one shell which
cannot be covered by 2k colors and has more than k³(k+1)/2 distinct triples.
The sparse-triple theorem in registry PR 41693 supplies the second conclusion. -/
theorem heavy_uncoverable_shell {N k : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (bad : ¬ HasThreeCover S (8 * k + 1)) :
    ∃ j : ℕ, let T := S ∩ Finset.Ioc (2 * 2 ^ j) (4 * 2 ^ j)
      ¬ HasThreeCover T (k + k) ∧
      k ^ 3 * (k + 1) < 2 * ((T.powersetCard 3).filter
        (fun U => ∃ a d : ℕ, 0 < d ∧ U = {a, a + d, a + 2 * d})).card := by
  classical
  have bound : 4 * (k + k) + 1 = 8 * k + 1 := by omega
  obtain ⟨j, noCover⟩ := uncoverable_shell (c := k + k) S hS (bound ▸ bad)
  refine ⟨j, noCover, ?_⟩
  by_contra! sparse
  obtain ⟨B, covered, valid⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.progression_cover
      _ k hk sparse
  exact noCover ⟨B, covered, fun i => (valid i).2⟩

end Erdos142Packing
