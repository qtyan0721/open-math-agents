import RegistryHeavyShell
import ThreePalette

/-! # Localization of the obstruction at six times the alteration parameter -/

namespace Erdos142Packing

open scoped Classical

/-- A global obstruction yields a local obstruction on one full dyadic shell. -/
theorem three_palette_uncoverable_shell {N c : ℕ} (hc : 0 < c) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (bad : ¬ HasThreeCover S (3 * c)) :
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
  obtain ⟨C, cover, valid⟩ := three_palette_cover hc S hS (fun j i => (B j i : Set ℕ)) localCover frees
  exact bad ⟨C, cover.ge, fun i => (valid i).2⟩

/-- Any obstruction to an 6k-color cover contains one shell which
cannot be covered by 2k colors and has more than k³(k+1)/2 distinct triples.
The sparse-triple theorem in registry PR 41693 supplies the second conclusion. -/
theorem three_palette_heavy_shell {N k : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (bad : ¬ HasThreeCover S (6 * k)) :
    ∃ j : ℕ, let T := S ∩ Finset.Ioc (2 * 2 ^ j) (4 * 2 ^ j)
      ¬ HasThreeCover T (k + k) ∧
      k ^ 3 * (k + 1) < 2 * ((T.powersetCard 3).filter
        (fun U => ∃ a d : ℕ, 0 < d ∧ U = {a, a + d, a + 2 * d})).card := by
  classical
  have bound : 3 * (k + k) = 6 * k := by omega
  obtain ⟨j, noCover⟩ := three_palette_uncoverable_shell (c := k + k) (by omega) S hS (bound ▸ bad)
  refine ⟨j, noCover, ?_⟩
  by_contra! sparse
  obtain ⟨B, covered, valid⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.progression_cover
      _ k hk sparse
  exact noCover ⟨B, covered, fun i => (valid i).2⟩

end Erdos142Packing
