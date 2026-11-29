import Erdos142DyadicCovers

/-! # Three palettes for dyadic shells -/

namespace Erdos142Packing

/-- Cuts at 0,1,2,3,4,6,8,12,... . Two successive half-shells make one full shell. -/
def halfCut : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | n + 4 => 2 * halfCut (n + 2)

private theorem evenCut (j : ℕ) : halfCut (2*j+2) = 2 * 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+2 = 2*j+4 by omega, halfCut, ih, pow_succ]
    omega

private theorem oddCut (j : ℕ) : halfCut (2*j+3) = 3 * 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+3 = (2*j+1)+4 by omega, halfCut, show 2*j+1+2=2*j+3 by omega, ih, pow_succ]
    omega

private theorem cutSteps (n : ℕ) : halfCut n < halfCut (n+1) ∧
    (2 ≤ n → 2 * halfCut (n+1) ≤ 3 * halfCut n) := by
  match n with
  | 0 | 1 => decide
  | m+2 =>
    let j := m/2
    have parity : m=2*j ∨ m=2*j+1 := by dsimp [j]; omega
    rcases parity with h | h
    · rw [h,evenCut,show 2*j+2+1=2*j+3 by omega,oddCut]
      have := Nat.two_pow_pos j
      omega
    · rw [h,show 2*j+1+2=2*j+3 by omega, oddCut,show 2*j+3+1=2*(j+1)+2 by omega,evenCut,pow_succ]
      have := Nat.two_pow_pos j
      omega

private theorem gapBounds {i j : ℕ} (gap : i + 3 ≤ j) :
    2 * halfCut (i+1) ≤ halfCut j ∧ halfCut (j+1) + halfCut (i+1) ≤ 2 * halfCut j := by
  have mono := (strictMono_nat_of_lt_succ (fun n => (cutSteps n).1)).monotone
  have sep : 2 * halfCut (i+1) ≤ halfCut (i+3) := by
    cases i with
    | zero => decide
    | succ i => exact le_rfl
  have far := sep.trans (mono gap)
  have ratio := (cutSteps j).2 (by omega)
  exact ⟨far, by omega⟩

/-- If three successive half-shells separate two uses of a color, a
three-term progression of that color lies wholly in a single half-shell. -/
theorem every_third_half_free (p : ℕ) (V : ℕ → Set ℕ)
    (inside : ∀ j x, x ∈ V j → halfCut (3*j+p) < x ∧ x ≤ halfCut (3*j+p+1))
    (free : ∀ j, (V j).IsAPOfLengthFree 3) : (⋃ j, V j).IsAPOfLengthFree 3 := by
  intro T hT prog
  obtain ⟨x,d,card,desc⟩ := prog
  have mem (i : ℕ) (hi : i < 3) : x+i*d ∈ T := by
    rw [desc]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have existsLabel (i : ℕ) (hi : i < 3) : ∃ j, x+i*d ∈ V j := Set.mem_iUnion.mp (hT (mem i hi))
  choose! label hl using existsLabel
  have same := interval_family_confinement (fun j : ℕ => halfCut (3*j+p))
    (fun j => halfCut (3*j+p+1)) (m:=1) (r:=1) (by decide)
    (fun i j h => by simpa using (gapBounds (i:=3*i+p) (j:=3*j+p) (by omega)).1)
    (fun i j h => by simpa using (gapBounds (i:=3*i+p) (j:=3*j+p) (by omega)).2)
    x d label (fun i hi => inside _ _ (hl i hi))
  apply free (label 0) T _ ⟨x,d,card,desc⟩
  intro y hy
  rw [desc] at hy
  obtain ⟨i,hi,rfl⟩ := hy
  have lt : i < 3 := by exact_mod_cast hi
  simpa [same i lt] using hl i lt

/-- Three palettes suffice on an arbitrary finite positive set. The first
two points join the same cycle of half-shells. -/
theorem three_palette_cover {N c : ℕ} (hc : 0 < c) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (B : ℕ → Fin c → Set ℕ)
    (localCover : ∀ j x, x ∈ A → InBlock 2 4 2 j x → ∃ i, x ∈ B j i)
    (free : ∀ j i, (B j i).IsAPOfLengthFree 3) :
    ∃ C : Fin (3*c) → Finset ℕ, Finset.univ.biUnion C = A ∧
      ∀ i, C i ⊆ A ∧ ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let band (n : ℕ) : Set ℕ := Set.Ioc (halfCut n) (halfCut (n+1))
  let slice (n : ℕ) (i : Fin c) : Set ℕ :=
    if n < 2 then {n+1} else band n ∩ B ((n-2)/2) i
  have valid (n : ℕ) (i : Fin c) : (slice n i).IsAPOfLengthFree 3 := by
    dsimp only [slice]
    split_ifs with h
    · intro T sub prog
      have he := Set.encard_mono sub
      change ENat.card T ≤ _ at he
      rw [prog.card,Set.encard_singleton] at he
      exact he
    · exact fun T sub => free _ i T (fun _ hz => (sub hz).2)
  have loc (n : ℕ) (i : Fin c) {x : ℕ} (hx : x ∈ slice n i) : x ∈ band n := by
    by_cases h : n < 2
    · have eq : x = n+1 := by simpa only [slice,if_pos h,Set.mem_singleton_iff] using hx
      subst x
      rcases (by omega : n=0 ∨ n=1) with rfl | rfl <;> decide
    · exact ((show x ∈ band n ∩ B ((n-2)/2) i from by simpa only [slice,if_neg h] using hx)).1
  have covered (x : ℕ) (hx : x ∈ A) : ∃ n i, x ∈ slice n i := by
    have pos := (Finset.mem_Icc.mp (hA hx)).1
    by_cases sm : x ≤ 2
    · refine ⟨x-1,⟨0,hc⟩,?_⟩
      simp only [slice,if_pos (show x-1 < 2 by omega),Set.mem_singleton_iff]; omega
    have upper : ∃ j : ℕ, x ≤ 4*2^j := ⟨x, by have := Nat.lt_two_pow_self (n:=x); omega⟩
    let j := Nat.find upper
    have hi : x ≤ 4*2^j := Nat.find_spec upper
    have lo : 2*2^j < x := by
      cases h : j with
      | zero => simpa using (show 2 < x by omega)
      | succ i =>
        have prev := Nat.find_min upper (show i < j by omega)
        rw [pow_succ]; omega
    obtain ⟨i,hB⟩ := localCover j x hx ⟨lo,hi⟩
    by_cases low : x ≤ 3*2^j
    · refine ⟨2*j+2,i,?_⟩
      simp only [slice,show ¬ 2*j+2<2 by omega,if_false,show (2*j+2-2)/2=j by omega,
        Set.mem_inter_iff,band,Set.mem_Ioc,evenCut,show 2*j+2+1=2*j+3 by omega,oddCut]
      exact ⟨⟨lo,low⟩,hB⟩
    · refine ⟨2*j+3,i,?_⟩
      simp only [slice,show ¬ 2*j+3<2 by omega,if_false,show (2*j+3-2)/2=j by omega,
        Set.mem_inter_iff,band,Set.mem_Ioc,oddCut,show 2*j+3+1=2*(j+1)+2 by omega,evenCut,pow_succ]
      exact ⟨⟨by omega,by omega⟩,hB⟩
  let piece (p : Fin 3 × Fin c) : Set ℕ := ⋃ j, slice (3*j+p.1.val) p.2
  let C (i : Fin (3*c)) := A.filter (fun x => x ∈ piece (finProdFinEquiv.symm i))
  refine ⟨C,Finset.Subset.antisymm ?_ ?_,?_⟩
  · intro x hx
    obtain ⟨_,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1
  · intro x hx
    obtain ⟨n,i,hi⟩ := covered x hx
    let p : Fin 3 × Fin c := (⟨n%3,Nat.mod_lt _ (by decide)⟩,i)
    refine Finset.mem_biUnion.mpr ⟨finProdFinEquiv p,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,?_⟩⟩
    rw [Equiv.symm_apply_apply]
    exact Set.mem_iUnion.mpr ⟨n/3,by change x ∈ slice (3*(n/3)+n%3) i; rwa [Nat.div_add_mod]⟩
  · intro i
    let p := finProdFinEquiv.symm i
    have ok : (piece p).IsAPOfLengthFree 3 :=
      every_third_half_free _ _ (fun j x h => loc _ _ h) (fun j => valid _ _)
    exact ⟨Finset.filter_subset _ _,fun T sub => ok T (fun _ hz => (Finset.mem_filter.mp (sub hz)).2)⟩

end Erdos142Packing
