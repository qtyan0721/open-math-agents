import OMAReductions.R_oeis_a085807_R1_H2_R1
import Mathlib.Combinatorics.Hall.Finite

/-!
Integral Hall cuts for the matching-band transport in A085807.
-- Credit: @qtyan0721 (OpenAI Codex, GPT-6)
The original reduction is by @wispiANt (#43971). CubeJerry's desk notes
#613942 and #615616 describe the allowed local moves and finite max-flow tests.
We formalize the integer criterion and prove that only connected, single-layer
families with insufficient private capacity at every row can obstruct transport.
The capacity inequalities themselves remain open. The general supply-demand
criterion is classical (Gale, 1957); we use Mathlib's finite Hall theorem.
-/

namespace OMA.R_oeis_a085807_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a085807
open scoped BigOperators Classical

/-- Capacitated Hall on finite sets. Splitting each supply and capacity into units gives
an integer transport with exact row sums and with zero entries off its allowed edges. -/
theorem integer_transport {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (N : α → Finset β) (a : α → ℕ) (b : β → ℕ)
    (hNY : ∀ x ∈ X, N x ⊆ Y)
    (cuts : ∀ U ⊆ X, ∑ x ∈ U, a x ≤ ∑ y ∈ U.biUnion N, b y) :
    ∃ w : α → β → ℕ,
      (∀ x ∈ X, ∀ y, w x y ≠ 0 → y ∈ N x) ∧
      (∀ x ∈ X, ∑ y ∈ Y, w x y = a x) ∧
      (∀ y ∈ Y, ∑ x ∈ X, w x y ≤ b y) := by
  classical
  let L : Finset (Σ _ : α, ℕ) := X.sigma (fun x => range (a x))
  let t (z : L) : Finset (Σ _ : β, ℕ) := (N z.val.1).sigma (fun y => range (b y))
  have hall (W : Finset L) : W.card ≤ (W.biUnion t).card := by
    let U := W.image (fun z : L => z.val.1)
    have hU : U ⊆ X := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      exact (mem_sigma.mp z.property).1
    have e : (U.biUnion N).sigma (fun y => range (b y)) = W.biUnion t := by
      ext q
      constructor
      · intro h
        obtain ⟨hy, hb⟩ := mem_sigma.mp h
        obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp hy
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
        exact mem_biUnion.mpr ⟨z, hz, mem_sigma.mpr ⟨hxy, hb⟩⟩
      · intro h
        obtain ⟨z,hz,hm⟩ := mem_biUnion.mp h
        obtain ⟨hy,hb⟩ := mem_sigma.mp hm
        exact mem_sigma.mpr ⟨mem_biUnion.mpr ⟨z.val.1, mem_image_of_mem _ hz, hy⟩, hb⟩
    calc
      W.card ≤ (U.sigma (fun x => range (a x))).card :=
        card_le_card_of_injOn Subtype.val (fun z hz =>
          mem_sigma.mpr ⟨mem_image_of_mem _ hz, (mem_sigma.mp z.property).2⟩)
          Subtype.val_injective.injOn
      _ = ∑ x ∈ U, a x := by simp [card_sigma]
      _ ≤ ∑ y ∈ U.biUnion N, b y := cuts U hU
      _ = _ := by rw [← e, card_sigma]; simp
  obtain ⟨F,hFi,hF⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let R (x : α) := (univ : Finset L).filter (fun z => z.val.1 = x)
  let C (y : β) := (univ : Finset L).filter (fun z => (F z).1 = y)
  let w (x : α) (y : β) := ((R x).filter (fun z => (F z).1 = y)).card
  refine ⟨w, ?_, ?_, ?_⟩
  · intro x hx y hw
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero hw)
    obtain ⟨hr,hy⟩ := mem_filter.mp hz
    have h := (mem_sigma.mp (hF z)).1
    rwa [(mem_filter.mp hr).2, hy] at h
  · intro x hx
    have hrow : (R x).card = (range (a x)).card := by
      apply card_bij (fun (z : L) _ => z.val.2)
      · intro z hz
        have h := (mem_sigma.mp z.property).2
        rwa [(mem_filter.mp hz).2] at h
      · intro u hu v hv he
        apply Subtype.ext
        have h1 := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
        exact Sigma.ext h1 (heq_of_eq he)
      · intro k hk
        let z : L := ⟨⟨x,k⟩, mem_sigma.mpr ⟨hx,hk⟩⟩
        exact ⟨z, mem_filter.mpr ⟨mem_univ _,rfl⟩, rfl⟩
    calc
      ∑ y ∈ Y, w x y = (R x).card :=
        (card_eq_sum_card_fiberwise (f := fun z : L => (F z).1) (s := R x)
          (t := Y) (fun z _ => hNY _ (mem_sigma.mp z.property).1 (mem_sigma.mp (hF z)).1)).symm
      _ = a x := by simpa using hrow
  · intro y hy
    have eqw (x : α) : w x y = ((C y).filter (fun z => z.val.1 = x)).card := by
      apply congrArg Finset.card
      ext z
      simp [R, C, and_comm]
    simp_rw [eqw]
    rw [← card_eq_sum_card_fiberwise (f := fun z : L => z.val.1) (s := C y)
      (t := X) (fun z _ => (mem_sigma.mp z.property).1)]
    rw [← card_range (b y)]
    apply card_le_card_of_injOn (fun z : L => (F z).2)
    · intro z hz
      have h := (mem_sigma.mp (hF z)).2
      rwa [(mem_filter.mp hz).2] at h
    · intro u hu v hv he
      apply hFi
      exact Sigma.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) (heq_of_eq he)

/-- Two ways to reduce a Hall test: separate disjoint neighborhoods or peel a row
whose private capacity covers it. A minimal failing nonsingleton must survive both. -/
theorem cuts_of_irreducible {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (N : α → Finset β) (a : α → ℕ) (b : β → ℕ)
    (one : ∀ x ∈ X, a x ≤ ∑ y ∈ N x, b y)
    (core : ∀ U ⊆ X, 2 ≤ U.card →
      (∀ V ⊂ U, V.Nonempty → ¬ Disjoint (V.biUnion N) ((U \ V).biUnion N)) →
      (∀ x ∈ U, (∑ y ∈ N x \ (U.erase x).biUnion N, b y) < a x) →
      ∑ x ∈ U, a x ≤ ∑ y ∈ U.biUnion N, b y) :
    ∀ U ⊆ X, ∑ x ∈ U, a x ≤ ∑ y ∈ U.biUnion N, b y := by
  classical
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hU
    rcases U.eq_empty_or_nonempty with rfl | hn
    · simp
    by_cases hcard : U.card = 1
    · obtain ⟨x,rfl⟩ := card_eq_one.mp hcard
      simpa using one x (hU (mem_singleton_self x))
    have htwo : 2 ≤ U.card := by have := card_pos.mpr hn; omega
    by_cases hconn : ∀ V ⊂ U, V.Nonempty → ¬ Disjoint (V.biUnion N) ((U \ V).biUnion N)
    · by_cases hpriv : ∀ x ∈ U, (∑ y ∈ N x \ (U.erase x).biUnion N, b y) < a x
      · exact core U hU htwo hconn hpriv
      · push Not at hpriv
        obtain ⟨x,hx,hxcap⟩ := hpriv
        have he := ih (U.erase x) (erase_ssubset hx) (erase_subset _ _ |>.trans hU)
        have hneigh : U.biUnion N = N x ∪ (U.erase x).biUnion N := by
          conv_lhs => rw [← insert_erase hx]
          rw [biUnion_insert]
        have hdis : Disjoint (N x \ (U.erase x).biUnion N) ((U.erase x).biUnion N) :=
          disjoint_sdiff_self_left
        calc
          ∑ i ∈ U, a i = a x + ∑ i ∈ U.erase x, a i := (add_sum_erase U a hx).symm
          _ ≤ _ := add_le_add hxcap he
          _ = ∑ y ∈ U.biUnion N, b y := by
            rw [← sum_union hdis, sdiff_union_self_eq_union, hneigh]
    · push Not at hconn
      obtain ⟨V,hVU,hV,hd⟩ := hconn
      have hv := ih V hVU ((Finset.ssubset_iff_subset_ne.mp hVU).1.trans hU)
      have hs := ih (U \ V) (sdiff_ssubset (Finset.ssubset_iff_subset_ne.mp hVU).1 hV) (sdiff_subset.trans hU)
      have hun := union_sdiff_of_subset (Finset.ssubset_iff_subset_ne.mp hVU).1
      calc
        ∑ i ∈ U, a i = (∑ i ∈ V, a i) + ∑ i ∈ U \ V, a i := by
          rw [← sum_union disjoint_sdiff_self_right, hun]
        _ ≤ _ := add_le_add hv hs
        _ = ∑ y ∈ U.biUnion N, b y := by rw [← sum_union hd, ← union_biUnion, hun]

/-- Every feasible transport obeys all its neighborhood inequalities. Together
with integer_transport, this identifies the cut tests as an exact criterion. -/
theorem cuts_of_transport {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (N : α → Finset β) (a : α → ℕ) (b : β → ℕ)
    (hNY : ∀ x ∈ X, N x ⊆ Y) (w : α → β → ℕ)
    (support : ∀ x ∈ X, ∀ y ∈ Y, w x y ≠ 0 → y ∈ N x)
    (rows : ∀ x ∈ X, a x ≤ ∑ y ∈ Y, w x y)
    (cols : ∀ y ∈ Y, ∑ x ∈ X, w x y ≤ b y)
    (U : Finset α) (hU : U ⊆ X) :
    ∑ x ∈ U, a x ≤ ∑ y ∈ U.biUnion N, b y := by
  classical
  have hB : U.biUnion N ⊆ Y := by
    intro y hy
    obtain ⟨x,hx,hm⟩ := mem_biUnion.mp hy
    exact hNY x (hU hx) hm
  calc
    ∑ x ∈ U, a x ≤ ∑ x ∈ U, ∑ y ∈ U.biUnion N, w x y := by
      apply sum_le_sum
      intro x hx
      rw [sum_subset hB (fun y hy hn => by
        by_contra hz
        exact hn (mem_biUnion.mpr ⟨x,hx,support x (hU hx) y hy hz⟩))]
      exact rows x (hU hx)
    _ = ∑ y ∈ U.biUnion N, ∑ x ∈ U, w x y := sum_comm
    _ ≤ _ := sum_le_sum (fun y hy =>
      (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => Nat.zero_le _)).trans (cols y (hB hy)))

/-- Disconnected orientation layers never enter the same irreducible cut. -/
theorem constant_layer_of_overlap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (N : α → Finset β) (source : α → ℕ) (dest : β → ℕ)
    (hN : ∀ x ∈ U, ∀ y ∈ N x, source x = dest y)
    (hn : U.Nonempty)
    (hc : ∀ V ⊂ U, V.Nonempty → ¬ Disjoint (V.biUnion N) ((U \ V).biUnion N)) :
    ∃ q, ∀ x ∈ U, source x = q := by
  classical
  obtain ⟨x₀,hx₀⟩ := hn
  let V := U.filter (fun x => source x = source x₀)
  have he : V = U := by
    by_contra h
    have hv : V ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,h⟩
    obtain ⟨y,hy,hz⟩ := Finset.not_disjoint_iff.mp
      (hc V hv ⟨x₀, mem_filter.mpr ⟨hx₀,rfl⟩⟩)
    obtain ⟨v,hh,hw⟩ := mem_biUnion.mp hy
    obtain ⟨z,hm,ht⟩ := mem_biUnion.mp hz
    obtain ⟨hzu,hzv⟩ := mem_sdiff.mp hm
    exact hzv (mem_filter.mpr ⟨hzu, (hN z hzu y ht).trans
      ((hN v (mem_filter.mp hh).1 y hw).symm.trans (mem_filter.mp hh).2)⟩)
  exact ⟨source x₀,fun x hx => (mem_filter.mp (he.symm ▸ hx : x ∈ V)).2⟩

/-- A row from the upper part of the far matching cannot move into the lower
part of the near matching, or conversely, even when n = 2d. -/
theorem preserves_upper_count {n d : ℕ} (hnd : n ≤ 2*d) (S T : Finset (Fin n))
    (hS : ∀ i ∈ S, i.val + (d+1) < n ∨ d+1 ≤ i.val)
    (p : S ≃ T)
    (hp : ∀ i : S, Int.natAbs ((i.val.val : ℤ) - (p i).val.val) ≤ 1) :
    (S.filter (fun i => i.val < d)).card = (T.filter (fun i => i.val < d)).card := by
  classical
  have side (i : S) : i.val.val < d ↔ (p i).val.val < d := by
    have hs := hS i.val i.property
    have ha : |(i.val.val : ℤ) - (p i).val.val| ≤ 1 := by
      have h : (((i.val.val : ℤ) - (p i).val.val).natAbs : ℤ) ≤ 1 := by exact_mod_cast hp i
      simpa only [Int.natCast_natAbs] using h
    obtain ⟨hl,hu⟩ := abs_le.mp ha
    omega
  apply card_bij (fun i hi => (p ⟨i,(mem_filter.mp hi).1⟩).val)
  · intro i hi
    exact mem_filter.mpr ⟨(p _).property, (side _).mp (mem_filter.mp hi).2⟩
  · intro i hi j hj h
    exact congrArg Subtype.val (p.injective (Subtype.ext h))
  · intro j hj
    let v : T := ⟨j,(mem_filter.mp hj).1⟩
    let u := p.symm v
    have huv : p u = v := p.apply_symm_apply v
    have hs : u.val.val < d := (side u).mpr (by rw [huv]; exact (mem_filter.mp hj).2)
    exact ⟨u.val,mem_filter.mpr ⟨u.property,hs⟩,congrArg Subtype.val huv⟩

/-- An individual source minor must fit in its positive-capacity neighbors. -/
def H1 : Prop := ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → n ≤ 2*d →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d+1) < r →
    let A := toeplitzMatrix n (fun x => if x = d then f (d+1) else f x)
    let B (e : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val)
    let c (e : ℕ) (i : Fin n) := if i.val + e < n then i.val + e else i.val - e
    let M (e : ℕ) (S : Finset (Fin n)) := (∑ σ : Equiv.Perm (Fin n),
      if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
        ∏ i ∈ Sᶜ, A i (σ i) else 0).toNat
    ∀ k, 2 ≤ k → k ≤ 2*(n-(d+1)) →
    let X := (B (d+1)).powersetCard k
    let Y := (B d).powersetCard k
    let N (S : Finset (Fin n)) := Y.filter (fun T => 0 < M d T ∧
      ∃ p : S ≃ T, ∀ i : S,
        Int.natAbs ((i.val.val : ℤ) - (p i).val.val) ≤ 1 ∧
        Int.natAbs ((c (d+1) i.val : ℤ) - c d (p i).val) ≤ 1)
    ∀ S ∈ X, M (d+1) S ≤ ∑ T ∈ N S, M d T

/-- The remaining obstructions involve competing minors in a single orientation layer. -/
def H2 : Prop := ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → n ≤ 2*d →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d+1) < r →
    let A := toeplitzMatrix n (fun x => if x = d then f (d+1) else f x)
    let B (e : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val)
    let c (e : ℕ) (i : Fin n) := if i.val + e < n then i.val + e else i.val - e
    let M (e : ℕ) (S : Finset (Fin n)) := (∑ σ : Equiv.Perm (Fin n),
      if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
        ∏ i ∈ Sᶜ, A i (σ i) else 0).toNat
    ∀ k, 2 ≤ k → k ≤ 2*(n-(d+1)) →
    let X := (B (d+1)).powersetCard k
    let Y := (B d).powersetCard k
    let N (S : Finset (Fin n)) := Y.filter (fun T => 0 < M d T ∧
      ∃ p : S ≃ T, ∀ i : S,
        Int.natAbs ((i.val.val : ℤ) - (p i).val.val) ≤ 1 ∧
        Int.natAbs ((c (d+1) i.val : ℤ) - c d (p i).val) ≤ 1)
    ∀ U ⊆ X, 2 ≤ U.card →
      (∃ q, ∀ S ∈ U, (S.filter (fun i => i.val < d)).card = q) →
      (∀ V ⊂ U, V.Nonempty → ¬ Disjoint (V.biUnion N) ((U \ V).biUnion N)) →
      (∀ S ∈ U, (∑ T ∈ N S \ (U.erase S).biUnion N, M d T) < M (d+1) S) →
      ∑ S ∈ U, M (d+1) S ≤ ∑ T ∈ U.biUnion N, M d T

theorem main : H1 → H2 → OMA.R_oeis_a085807_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ n r d f hn hd hdr hr hnd h0 hf hfrozen hfd hnext
  let A := toeplitzMatrix n (fun x => if x = d then f (d+1) else f x)
  let B (e : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val)
  let c (e : ℕ) (i : Fin n) := if i.val + e < n then i.val + e else i.val - e
  let P (e : ℕ) (S : Finset (Fin n)) : ℤ := ∑ σ : Equiv.Perm (Fin n),
    if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
      ∏ i ∈ Sᶜ, A i (σ i) else 0
  let M (e : ℕ) (S : Finset (Fin n)) := (P e S).toNat
  have hnon (e : ℕ) (S : Finset (Fin n)) : 0 ≤ P e S := by
    apply sum_nonneg
    intro σ _
    split_ifs
    · exact prod_nonneg (fun i _ => Int.natCast_nonneg _)
    · rfl
  intro A₀ B₀ c₀ P₀ k hk hk' X₀ Y₀
  let X := (B (d+1)).powersetCard k
  let Y := (B d).powersetCard k
  let N (S : Finset (Fin n)) := Y.filter (fun T => 0 < M d T ∧
    ∃ p : S ≃ T, ∀ i : S,
      Int.natAbs ((i.val.val : ℤ) - (p i).val.val) ≤ 1 ∧
      Int.natAbs ((c (d+1) i.val : ℤ) - c d (p i).val) ≤ 1)
  have hcut := h₂ n r d f hn hd hdr hr hnd h0 hf hfrozen hfd hnext k hk hk'
  have cuts : ∀ U ⊆ X, ∑ S ∈ U, M (d+1) S ≤ ∑ T ∈ U.biUnion N, M d T := by
    apply cuts_of_irreducible X N (M (d+1)) (M d)
    · exact h₁ n r d f hn hd hdr hr hnd h0 hf hfrozen hfd hnext k hk hk'
    · intro U hU htwo hc hp
      apply hcut U hU htwo _ hc hp
      let layer (S : Finset (Fin n)) := (S.filter (fun i => i.val < d)).card
      apply constant_layer_of_overlap U N layer layer _ (card_pos.mp (by omega)) hc
      intro S hS T hT
      obtain ⟨p,hp'⟩ := (mem_filter.mp hT).2.2
      exact preserves_upper_count hnd S T
        (fun i hi => (mem_filter.mp ((mem_powersetCard.mp (hU hS)).1 hi)).2)
        p (fun i => (hp' i).1)
  obtain ⟨w,ws,wr,wc⟩ := integer_transport X Y N (M (d+1)) (M d)
    (fun S _ => filter_subset _ _) cuts
  refine ⟨fun S T => (w S T : ℤ), ?_, ?_, ?_⟩
  · intro S hS T hT
    refine ⟨Int.natCast_nonneg _,fun hnz => ?_⟩
    change (w S T : ℤ) ≠ 0 at hnz
    have hmem := ws S hS T (fun h => hnz (by simp [h]))
    exact (mem_filter.mp hmem).2.2
  · intro S hS
    have h := congrArg (fun z : ℕ => (z : ℤ)) (wr S hS)
    change P (d+1) S ≤ ∑ T ∈ Y, (w S T : ℤ)
    simpa only [Nat.cast_sum, M, Int.toNat_of_nonneg (hnon _ _)] using h.symm.le
  · intro T hT
    have h : ((∑ S ∈ X, w S T : ℕ) : ℤ) ≤ (M d T : ℤ) := by exact_mod_cast wc T hT
    change ∑ S ∈ X, (w S T : ℤ) ≤ P d T
    simpa only [Nat.cast_sum, M, Int.toNat_of_nonneg (hnon _ _)] using h

end OMA.R_oeis_a085807_R1_H2_R1_H2_R1
