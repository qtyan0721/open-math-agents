import ThreePalette

/-! # A four-term-free witness requiring three global colors -/

namespace Erdos142Packing

/-- A finite, decidable test for a nonconstant progression using its first two terms. -/
def finiteRunFree (S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → ∃ i ∈ Finset.range k, x+i*(y-x) ∉ S

instance (S : Finset ℕ) (k : ℕ) : Decidable (finiteRunFree S k) := by
  unfold finiteRunFree
  infer_instance

theorem finiteRunFree_iff (S : Finset ℕ) {k : ℕ} (hk : 1 < k) :
    finiteRunFree S k ↔ (S : Set ℕ).IsAPOfLengthFree k := by
  rw [free_iff_no_positive_run hk]
  constructor
  · intro test
    rintro ⟨x,d,hd,mem⟩
    have first : x ∈ S := by simpa using mem 0 (by omega)
    have second : x+d ∈ S := by simpa using mem 1 hk
    obtain ⟨i,hi,out⟩ := test x first (x+d) second (by omega)
    exact out (by simpa using mem i (Finset.mem_range.mp hi))
  · intro norun x _ y _ hxy
    by_contra! all
    exact norun ⟨x,y-x,by omega,fun i hi => all i (Finset.mem_range.mpr hi)⟩

/-- Each full shell intersects this set in at most three points.
It contains no four-term run, but any two-coloring makes a monochromatic triple. -/
def paletteWitness : Finset ℕ := {1,3,5,9,10,15,17,19,29}

theorem paletteWitness_four_free : (paletteWitness : Set ℕ).IsAPOfLengthFree 4 :=
  (finiteRunFree_iff _ (by decide)).mp (by decide)

theorem paletteWitness_shells_free (j : ℕ) :
    (↑(paletteWitness ∩ Finset.Ioc (2*2^j) (4*2^j)) : Set ℕ).IsAPOfLengthFree 3 := by
  apply (finiteRunFree_iff _ (by decide)).mp
  by_cases small : j < 4
  · interval_cases j <;> decide
  · have grow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ j by omega)
    have bounded : ∀ x ∈ paletteWitness, x ≤ 29 := by decide
    intro x hx
    obtain ⟨mem,interval⟩ := Finset.mem_inter.mp hx
    have := (Finset.mem_Ioc.mp interval).1
    have := bounded x mem
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem witness_partitions :
    ∀ U ∈ paletteWitness.powerset, ¬ (finiteRunFree U 3 ∧ finiteRunFree (paletteWitness \ U) 3) := by
  decide

theorem paletteWitness_no_two_cover (C : Fin 2 → Finset ℕ)
    (cover : paletteWitness ⊆ Finset.univ.biUnion C)
    (free : ∀ i, ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) : False := by
  let U := paletteWitness ∩ C 0
  have left : U ⊆ C 0 := Finset.inter_subset_right
  have right : paletteWitness \ U ⊆ C 1 := by
    intro x hx
    obtain ⟨hS,hU⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (cover hS)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact (hU (Finset.mem_inter.mpr ⟨hS,hi⟩)).elim
    · exact hi
  apply witness_partitions U (Finset.mem_powerset.mpr Finset.inter_subset_left)
  constructor
  · exact (finiteRunFree_iff _ (by decide)).mpr (fun T sub => free 0 T (fun _ hx => left (sub hx)))
  · exact (finiteRunFree_iff _ (by decide)).mpr (fun T sub => free 1 T (fun _ hx => right (sub hx)))

/-- The example has an explicit partition with three colors. -/
theorem paletteWitness_three_cover :
    ∃ C : Fin 3 → Finset ℕ, Finset.univ.biUnion C = paletteWitness ∧
      ∀ i, (C i : Set ℕ).IsAPOfLengthFree 3 := by
  let C : Fin 3 → Finset ℕ := ![{1, 3, 9, 10}, {5, 15, 17}, {19, 29}]
  refine ⟨C, ?_, ?_⟩
  · decide
  · have check : ∀ i : Fin 3, finiteRunFree (C i) 3 := by decide
    exact fun i => (finiteRunFree_iff _ (by decide)).mp (check i)

end Erdos142Packing
