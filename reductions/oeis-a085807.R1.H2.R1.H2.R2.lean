import OMAReductions.R_oeis_a085807_R1_H2_R1
import Mathlib.Combinatorics.Hall.Finite

/-!
Reflection-invariant cut certificates for the far-band minor transport in A085807.
-- Credit: @qtyan0721 (OpenAI Codex, GPT-6)
The original transport problem is @wispiANt's reduction #43971. CubeJerry's
notes #613942 and #615616 describe the local matching graph. The finite
integral transport lemma is reused from @qtyan0721's research note #722031
and fork commit e311da6. The new arguments pass to simultaneous reflection
of rows and columns and peel entire source orbits using their private capacity.
-/

namespace OMA.R_oeis_a085807_R1_H2_R1_H2_R2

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

/-- Averaging two cut inequalities without dividing the integer supplies.
The neighborhood of an intersection can be smaller than the intersection of neighborhoods. -/
theorem all_cuts_of_stable {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (N : α → Finset β) (a : α → ℕ) (b : β → ℕ)
    (s : α → α) (hs : Function.Involutive s) (hX : (∀ z ∈ X, s z ∈ X))
    (ha : ∀ x ∈ X, a (s x) = a x)
    (hb : ∀ U ⊆ X, (∑ y ∈ (U.image s).biUnion N, b y) = ∑ y ∈ U.biUnion N, b y)
    (tested : ∀ U ⊆ X, (∀ z ∈ U, s z ∈ U) → ∑ x ∈ U, a x ≤ ∑ y ∈ U.biUnion N, b y) :
    ∀ U ⊆ X, ∑ x ∈ U, a x ≤ ∑ y ∈ U.biUnion N, b y := by
  classical
  intro U hU
  let V := U.image s
  have hV : V ⊆ X := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hX x (hU hx)
  have flipV {x} (hx : x ∈ V) : s x ∈ U := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simpa only [hs i] using hi
  have un : (∀ z ∈ (U ∪ V), s z ∈ (U ∪ V)) := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_union_right _ (mem_image_of_mem s h)
    · exact mem_union_left _ (flipV h)
  have inter : (∀ z ∈ (U ∩ V), s z ∈ (U ∩ V)) := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨flipV hr, mem_image_of_mem s hl⟩
  have l1 := tested (U ∪ V) (union_subset hU hV) un
  have l2 := tested (U ∩ V) (inter_subset_left.trans hU) inter
  have small : (U ∩ V).biUnion N ⊆ U.biUnion N ∩ V.biUnion N := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    obtain ⟨hu,hv⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hu,hy⟩, mem_biUnion.mpr ⟨x,hv,hy⟩⟩
  have la : (∑ x ∈ V, a x) = ∑ x ∈ U, a x := by
    dsimp [V]
    rw [sum_image (fun _ _ _ _ h => hs.injective h)]
    exact sum_congr rfl (fun x hx => ha x (hU hx))
  have lb := hb U hU
  change (∑ y ∈ V.biUnion N, b y) = ∑ y ∈ U.biUnion N, b y at lb
  rw [union_biUnion] at l1
  have ua := sum_union_inter (s₁ := U) (s₂ := V) (f := a)
  have ub := sum_union_inter (s₁ := U.biUnion N) (s₂ := V.biUnion N) (f := b)
  have lc := sum_le_sum_of_subset_of_nonneg (f := b) small (fun _ _ _ => Nat.zero_le _)
  omega

/-- Peeling whole orbits preserves symmetry at every induction step. -/
theorem stable_cuts_of_orbits {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (N : α → Finset β) (a : α → ℕ) (b : β → ℕ)
    (s : α → α) (hs : Function.Involutive s)
    (one : ∀ x ∈ X, (∑ z ∈ ({x, s x} : Finset α), a z) ≤ ∑ y ∈ (({x, s x} : Finset α)).biUnion N, b y)
    (core : ∀ U ⊆ X, (∀ z ∈ U, s z ∈ U) →
      (∃ x ∈ U, ∃ z ∈ U, z ∉ ({x, s x} : Finset α)) →
      (∀ V ⊂ U, V.Nonempty → (∀ z ∈ V, s z ∈ V) → ¬ Disjoint (V.biUnion N) ((U \ V).biUnion N)) →
      (∀ x ∈ U, (∑ y ∈ (({x, s x} : Finset α)).biUnion N \ (U \ ({x, s x} : Finset α)).biUnion N, b y)
        < ∑ z ∈ ({x, s x} : Finset α), a z) →
      ∑ x ∈ U, a x ≤ ∑ y ∈ U.biUnion N, b y) :
    ∀ U ⊆ X, (∀ z ∈ U, s z ∈ U) → ∑ x ∈ U, a x ≤ ∑ y ∈ U.biUnion N, b y := by
  classical
  have sd {U V : Finset α} (hU : (∀ z ∈ U, s z ∈ U)) (hV : (∀ z ∈ V, s z ∈ V)) : (∀ z ∈ (U \ V), s z ∈ (U \ V)) := by
    intro x hx
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hU x hu, fun h => hv (hs x ▸ hV (s x) h)⟩
  have so (x : α) : (∀ z ∈ (({x, s x} : Finset α)), s z ∈ (({x, s x} : Finset α))) := by
    intro z hz
    rcases (by simpa using hz : z = x ∨ z = s x) with rfl | rfl
    · simp
    · simp [hs x]
  have osub {U : Finset α} (hU : (∀ z ∈ U, s z ∈ U)) {x} (hx : x ∈ U) : ({x, s x} : Finset α) ⊆ U := by
    intro z hz
    rcases (by simpa using hz : z = x ∨ z = s x) with rfl | rfl
    · exact hx
    · exact hU x hx
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hX hu
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨x,hx⟩ := hne
    by_cases multi : ∃ i ∈ U, ∃ j ∈ U, j ∉ ({i, s i} : Finset α)
    · by_cases conn : ∀ V ⊂ U, V.Nonempty → (∀ z ∈ V, s z ∈ V) →
          ¬ Disjoint (V.biUnion N) ((U \ V).biUnion N)
      · by_cases priv : ∀ i ∈ U, (∑ y ∈ (({i, s i} : Finset α)).biUnion N \ (U \ ({i, s i} : Finset α)).biUnion N, b y)
            < ∑ z ∈ ({i, s i} : Finset α), a z
        · exact core U hX hu multi conn priv
        · push Not at priv
          obtain ⟨i,hi,pay⟩ := priv
          let O := ({i, s i} : Finset α)
          have hO : O ⊆ U := osub hu hi
          have hon : O.Nonempty := ⟨i, by simp [O]⟩
          have rest := ih (U \ O) (sdiff_ssubset hO hon) (sdiff_subset.trans hX) (sd hu (so i))
          have splitU : O ∪ (U \ O) = U := union_sdiff_of_subset hO
          calc
            ∑ z ∈ U, a z = (∑ z ∈ O, a z) + ∑ z ∈ U \ O, a z := by
              rw [← sum_union disjoint_sdiff_self_right, splitU]
            _ ≤ _ := add_le_add pay rest
            _ = _ := by
              rw [← sum_union disjoint_sdiff_self_left, sdiff_union_self_eq_union,
                ← union_biUnion, union_sdiff_of_subset hO]
      · push Not at conn
        obtain ⟨V,hVU,hV,sV,dis⟩ := conn
        have sub := (Finset.ssubset_iff_subset_ne.mp hVU).1
        have lv := ih V hVU (sub.trans hX) sV
        have lr := ih (U \ V) (sdiff_ssubset sub hV) (sdiff_subset.trans hX) (sd hu sV)
        have eq := union_sdiff_of_subset sub
        calc
          ∑ z ∈ U, a z = (∑ z ∈ V, a z) + ∑ z ∈ U \ V, a z := by
            rw [← sum_union disjoint_sdiff_self_right, eq]
          _ ≤ _ := add_le_add lv lr
          _ = _ := by rw [← sum_union dis, ← union_biUnion, eq]
    · have eq : U = ({x, s x} : Finset α) := Subset.antisymm
          (fun z hz => by by_contra hh; exact multi ⟨x,hx,z,hz,hh⟩) (osub hu hx)
      simpa only [eq] using one x (hX hx)

/-- Simultaneous reversal preserves the marked permanental minors and the local
row-and-column matching graph at the far bands, including the boundary n = 2d. -/
theorem reflection_data {n d k : ℕ} (hnd : n ≤ 2*d) (A : Fin n → Fin n → ℤ)
    (hA : ∀ i j, A i.rev j.rev = A i j) :
    let F (S : Finset (Fin n)) := S.image Fin.rev
    let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
    let B (e : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val)
    let c (e : ℕ) (i : Fin n) := if i.val + e < n then i.val + e else i.val - e
    let M (e : ℕ) (S : Finset (Fin n)) := ∑ σ : Equiv.Perm (Fin n),
      if ∀ i ∈ S, D i (σ i) = e then ∏ i ∈ Sᶜ, A i (σ i) else 0
    let near (S T : Finset (Fin n)) := ∃ p : S ≃ T, ∀ i : S, D i.val (p i).val ≤ 1 ∧
      Int.natAbs ((c (d+1) i.val : ℤ) - c d (p i).val) ≤ 1
    let N (S : Finset (Fin n)) := ((B d).powersetCard k).filter (near S)
    Function.Involutive F ∧ (∀ S ∈ (B (d+1)).powersetCard k, F S ∈ (B (d+1)).powersetCard k) ∧
      (∀ e S, M e (F S) = M e S) ∧ (∀ U ⊆ (B (d+1)).powersetCard k,
      (U.image F).biUnion N = (U.biUnion N).image F) := by
  classical
  intro F D B c M near N
  have memF {S : Finset (Fin n)} {i : Fin n} : i ∈ F S ↔ i.rev ∈ S := by
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      simpa using hj
    · intro h
      exact mem_image.mpr ⟨i.rev,h,Fin.rev_rev i⟩
  have F2 : Function.Involutive F := by
    intro S
    ext i
    simp only [memF,Fin.rev_rev]
  have dist (i j : Fin n) : D i.rev j.rev = D i j := by
    have hi := i.isLt
    have hj := j.isLt
    have h : ((i.rev.val : ℤ) - j.rev.val) = -((i.val : ℤ) - j.val) := by
      simp only [Fin.val_rev]
      omega
    exact (congrArg Int.natAbs h).trans (Int.natAbs_neg _)
  have act (e : ℕ) (i : Fin n) : i.rev ∈ B e ↔ i ∈ B e := by
    simp only [B,mem_filter,mem_univ,true_and,Fin.val_rev]
    have := i.isLt
    omega
  have partner {e : ℕ} (hn : n ≤ 2*e) (i : Fin n) (hi : i ∈ B e) :
      (c e i.rev : ℤ) = (n : ℤ) - 1 - c e i := by
    have hil := i.isLt
    simp only [B,mem_filter,mem_univ,true_and] at hi
    dsimp only [c]
    simp only [Fin.val_rev]
    split_ifs <;> omega
  have sub {e : ℕ} {S : Finset (Fin n)} (h : S ⊆ B e) : F S ⊆ B e :=
    fun i hi => (act e i).mp (h (memF.mp hi))
  have card {e : ℕ} {S : Finset (Fin n)} (h : S ∈ (B e).powersetCard k) :
      F S ∈ (B e).powersetCard k := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sub hs,(card_image_of_injective _ Fin.rev_injective).trans hc⟩
  let equiv (S : Finset (Fin n)) : S ≃ F S := {
    toFun := fun i => ⟨i.val.rev, memF.mpr (by simp)⟩
    invFun := fun i => ⟨i.val.rev, memF.mp i.property⟩
    left_inv := fun i => Subtype.ext (Fin.rev_rev i.val)
    right_inv := fun i => Subtype.ext (Fin.rev_rev i.val) }
  have edge {S T : Finset (Fin n)} (hS : S ⊆ B (d+1)) (ht : T ∈ N S) :
      F T ∈ N (F S) := by
    obtain ⟨hT,p,hp⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨card hT,?_⟩
    let q := ((equiv S).symm.trans p).trans (equiv T)
    refine ⟨q,?_⟩
    intro j
    obtain ⟨i,rfl⟩ := (equiv S).surjective j
    have hq : q ((equiv S) i) = (equiv T) (p i) := by simp [q]
    rw [hq]
    change D i.val.rev (p i).val.rev ≤ 1 ∧
      Int.natAbs ((c (d+1) i.val.rev : ℤ) - c d (p i).val.rev) ≤ 1
    rw [dist,partner (by omega : n ≤ 2*(d+1)) _ (hS i.property),
      partner hnd _ ((mem_powersetCard.mp hT).1 (p i).property), show
        ((n : ℤ) - 1 - c (d+1) i.val) - ((n : ℤ) - 1 - c d (p i).val)
          = -((c (d+1) i.val : ℤ) - c d (p i).val) by ring, Int.natAbs_neg]
    exact hp i
  refine ⟨F2,fun _ => card,?_,?_⟩
  · intro e S
    symm
    dsimp only [M]
    apply Fintype.sum_equiv Fin.revPerm.permCongr
    intro σ
    let τ := Fin.revPerm.permCongr σ
    have hτ (i : Fin n) : τ i.rev = (σ i).rev := by
      change (σ i.rev.rev).rev = (σ i).rev
      rw [Fin.rev_rev]
    have iff_mark : (∀ i ∈ S, D i (σ i) = e) ↔ (∀ j ∈ F S, D j (τ j) = e) := by
      constructor
      · intro h j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        rw [hτ,dist]
        exact h i hi
      · intro h i hi
        have hh := h i.rev (memF.mpr (by simpa only [Fin.rev_rev] using hi))
        rwa [hτ,dist] at hh
    change (if ∀ i ∈ S, D i (σ i) = e then _ else _) =
      (if ∀ j ∈ F S, D j (τ j) = e then _ else _)
    by_cases ht : ∀ i ∈ S, D i (σ i) = e
    · rw [if_pos ht,if_pos (iff_mark.mp ht)]
      apply prod_bij (fun (i : Fin n) _ => i.rev)
      · intro i hi
        simpa only [mem_compl,memF,Fin.rev_rev] using hi
      · intro i _ j _ hij
        exact Fin.rev_injective hij
      · intro j hj
        exact ⟨j.rev,by simpa only [mem_compl,memF] using hj,Fin.rev_rev _⟩
      · intro i _
        rw [hτ,hA]
    · rw [if_neg ht,if_neg (fun h => ht (iff_mark.mpr h))]
  · intro U hU
    ext T
    constructor
    · intro h
      obtain ⟨S,hs,ht⟩ := mem_biUnion.mp h
      obtain ⟨R,hr,rfl⟩ := mem_image.mp hs
      have hh := edge (sub (mem_powersetCard.mp (hU hr)).1) ht
      rw [F2 R] at hh
      exact mem_image.mpr ⟨F T,mem_biUnion.mpr ⟨R,hr,hh⟩,F2 _⟩
    · intro h
      obtain ⟨V,hv,rfl⟩ := mem_image.mp h
      obtain ⟨S,hs,ht⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨F S,mem_image_of_mem F hs,edge (mem_powersetCard.mp (hU hs)).1 ht⟩

/-- Demand of one reflection orbit fits in the union of its neighbors. -/
def H1 : Prop := ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → n ≤ 2*d →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d+1) < r →
    let A := toeplitzMatrix n (fun x => if x = d then f (d+1) else f x)
    let F (S : Finset (Fin n)) := S.image Fin.rev
    let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
    let B (e : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val)
    let c (e : ℕ) (i : Fin n) := if i.val + e < n then i.val + e else i.val - e
    let v (e : ℕ) (S : Finset (Fin n)) := (∑ σ : Equiv.Perm (Fin n),
      if ∀ i ∈ S, D i (σ i) = e then ∏ i ∈ Sᶜ, A i (σ i) else 0).toNat
    ∀ k, 2 ≤ k → k ≤ 2*(n-(d+1)) →
    let X := (B (d+1)).powersetCard k
    let N (S : Finset (Fin n)) := ((B d).powersetCard k).filter (fun (T : Finset (Fin n)) =>
      ∃ p : S ≃ T, ∀ i : S, D i.val (p i).val ≤ 1 ∧
        Int.natAbs ((c (d+1) i.val : ℤ) - c d (p i).val) ≤ 1)
    let O (S : Finset (Fin n)) := ({S, F S} : Finset (Finset (Fin n)))
    ∀ S ∈ X, (∑ R ∈ O S, v (d+1) R) ≤ ∑ T ∈ (O S).biUnion N, v d T

/-- Remaining comparisons among interacting orbits with insufficient private capacity. -/
def H2 : Prop := ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → n ≤ 2*d →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d+1) < r →
    let A := toeplitzMatrix n (fun x => if x = d then f (d+1) else f x)
    let F (S : Finset (Fin n)) := S.image Fin.rev
    let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
    let B (e : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val)
    let c (e : ℕ) (i : Fin n) := if i.val + e < n then i.val + e else i.val - e
    let v (e : ℕ) (S : Finset (Fin n)) := (∑ σ : Equiv.Perm (Fin n),
      if ∀ i ∈ S, D i (σ i) = e then ∏ i ∈ Sᶜ, A i (σ i) else 0).toNat
    ∀ k, 2 ≤ k → k ≤ 2*(n-(d+1)) →
    let X := (B (d+1)).powersetCard k
    let N (S : Finset (Fin n)) := ((B d).powersetCard k).filter (fun (T : Finset (Fin n)) =>
      ∃ p : S ≃ T, ∀ i : S, D i.val (p i).val ≤ 1 ∧
        Int.natAbs ((c (d+1) i.val : ℤ) - c d (p i).val) ≤ 1)
    let O (S : Finset (Fin n)) := ({S, F S} : Finset (Finset (Fin n)))
    ∀ U ⊆ X, (∀ S ∈ U, F S ∈ U) →
      (∃ S ∈ U, ∃ R ∈ U, R ∉ O S) →
      (∀ V ⊂ U, V.Nonempty → (∀ S ∈ V, F S ∈ V) →
         ¬ Disjoint (V.biUnion N) ((U \ V).biUnion N)) →
      (∀ S ∈ U, (∑ T ∈ (O S).biUnion N \ (U \ O S).biUnion N, v d T) < ∑ R ∈ O S, v (d+1) R) →
      (∑ S ∈ U, v (d+1) S) ≤ ∑ T ∈ U.biUnion N, v d T

theorem main : H1 → H2 → OMA.R_oeis_a085807_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ n r d f hn hd hdr hr hnd h0 hf hfrozen hfd hnext
  let A := toeplitzMatrix n (fun x => if x = d then f (d+1) else f x)
  let F (S : Finset (Fin n)) := S.image Fin.rev
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let B (e : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val + e < n ∨ e ≤ i.val)
  let c (e : ℕ) (i : Fin n) := if i.val + e < n then i.val + e else i.val - e
  let P (e : ℕ) (S : Finset (Fin n)) := ∑ σ : Equiv.Perm (Fin n),
    if ∀ i ∈ S, D i (σ i) = e then ∏ i ∈ Sᶜ, A i (σ i) else 0
  let v (e : ℕ) (S : Finset (Fin n)) := (P e S).toNat
  have hnon (e : ℕ) (S : Finset (Fin n)) : 0 ≤ P e S := by
    apply sum_nonneg
    intro σ _
    split_ifs
    · exact prod_nonneg (fun i _ => Int.natCast_nonneg _)
    · rfl
  have symA (i j : Fin n) : A i.rev j.rev = A i j := by
    have hi := i.isLt
    have hj := j.isLt
    have h : ((i.rev.val : ℤ) - j.rev.val) = -((i.val : ℤ) - j.val) := by
      simp only [Fin.val_rev]
      omega
    simp only [A,toeplitzMatrix,h,Int.natAbs_neg]
  intro A₀ B₀ c₀ P₀ k hk hk' X₀ Y₀
  let X := (B (d+1)).powersetCard k
  let Y := (B d).powersetCard k
  let N (S : Finset (Fin n)) := Y.filter (fun (T : Finset (Fin n)) =>
    ∃ p : S ≃ T, ∀ i : S, D i.val (p i).val ≤ 1 ∧
      Int.natAbs ((c (d+1) i.val : ℤ) - c d (p i).val) ≤ 1)
  obtain ⟨inv,hX,hP,hN⟩ := reflection_data (k := k) hnd A symA
  change Function.Involutive F at inv
  change ∀ U ⊆ X, (U.image F).biUnion N = (U.biUnion N).image F at hN
  have hv (e : ℕ) (S : Finset (Fin n)) : v e (F S) = v e S :=
    congrArg Int.toNat (hP e S)
  have hb (U : Finset (Finset (Fin n))) (hU : U ⊆ X) :
      (∑ T ∈ (U.image F).biUnion N, v d T) = ∑ T ∈ U.biUnion N, v d T := by
    rw [hN U hU,sum_image (fun _ _ _ _ h => inv.injective h)]
    exact sum_congr rfl (fun T _ => hv d T)
  have cuts := all_cuts_of_stable X N (v (d+1)) (v d) F inv hX (fun S _ => hv _ S) hb
    (stable_cuts_of_orbits X N (v (d+1)) (v d) F inv
      (h₁ n r d f hn hd hdr hr hnd h0 hf hfrozen hfd hnext k hk hk')
      (h₂ n r d f hn hd hdr hr hnd h0 hf hfrozen hfd hnext k hk hk'))
  obtain ⟨w,ws,wr,wc⟩ := integer_transport X Y N (v (d+1)) (v d)
    (fun S _ => filter_subset _ _) cuts
  refine ⟨fun S T => (w S T : ℤ), ?_, ?_, ?_⟩
  · intro S hS T hT
    refine ⟨Int.natCast_nonneg _,fun hnz => ?_⟩
    change (w S T : ℤ) ≠ 0 at hnz
    exact (mem_filter.mp (ws S hS T (fun h => hnz (by simp [h])))).2
  · intro S hS
    have h := congrArg (fun z : ℕ => (z : ℤ)) (wr S hS)
    change P (d+1) S ≤ ∑ T ∈ Y, (w S T : ℤ)
    simpa only [Nat.cast_sum, v, Int.toNat_of_nonneg (hnon _ _)] using h.symm.le
  · intro T hT
    have h : ((∑ S ∈ X, w S T : ℕ) : ℤ) ≤ (v d T : ℤ) := by exact_mod_cast wc T hT
    change ∑ S ∈ X, (w S T : ℤ) ≤ P d T
    simpa only [Nat.cast_sum, v, Int.toNat_of_nonneg (hnon _ _)] using h

end OMA.R_oeis_a085807_R1_H2_R1_H2_R2
