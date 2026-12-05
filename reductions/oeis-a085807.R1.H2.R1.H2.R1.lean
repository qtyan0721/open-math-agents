import OMAReductions.R_oeis_a085807_R1_H2_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Order.Interval.Finset.Fin

/-!
For the adjacent matching bands of A085807, each admissible row bijection
pairs rows in increasing order. A consecutive run of k low marks admits
exactly k+1 images, parametrized by the first mark that moves right.

With neighbors determined by sorted ranks, the integer transport problem
reduces to Hall inequalities for permanent minors. Only individual sources
and families connected by shared targets need be tested. Every such family
has a common count of low-row marks. The two minor estimates remain open.
The capacitated Hall argument uses Mathlib's finite marriage theorem.
-/
-- Credit: @qtyan0721

namespace OMA.R_oeis_a085807_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a085807

/-- Integral, capacitated Hall criterion. A zero capacity creates no slots. -/
theorem transport_of_cuts {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (a : I → ℕ) (b : J → ℕ) (N : I → Finset J)
    (cuts : ∀ P : Finset I, ∑ i ∈ P, a i ≤ ∑ j ∈ P.biUnion N, b j) :
    ∃ w : I → J → ℕ, (∀ i j, w i j ≠ 0 → j ∈ N i) ∧
      (∀ i, ∑ j, w i j = a i) ∧ (∀ j, ∑ i, w i j ≤ b j) := by
  classical
  let slots (P : Finset I) := P.sigma (fun i => (univ : Finset (Fin (a i))))
  let room (Q : Finset J) := Q.sigma (fun j => (univ : Finset (Fin (b j))))
  let opts (x : ((i : I) × Fin (a i))) : Finset ((j : J) × Fin (b j)) := room (N x.1)
  have hhall (U : Finset ((i : I) × Fin (a i))) : U.card ≤ (U.biUnion opts).card := by
    let P := U.image Sigma.fst
    have hu : U ⊆ slots P := by
      intro x hx
      exact mem_sigma.mpr ⟨mem_image_of_mem Sigma.fst hx, mem_univ _⟩
    have heq : U.biUnion opts = room (P.biUnion N) := by
      ext y
      simp [opts, room, P, mem_sigma]
    calc
      U.card ≤ (slots P).card := card_le_card hu
      _ = ∑ i ∈ P, a i := by simp [slots, card_sigma]
      _ ≤ ∑ j ∈ P.biUnion N, b j := cuts P
      _ = (U.biUnion opts).card := by simp [heq, room, card_sigma]
  obtain ⟨f, hf, hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' opts).mp hhall
  let row (i : I) : Finset ((i : I) × Fin (a i)) := slots {i}
  let col (j : J) : Finset ((j : J) × Fin (b j)) := room {j}
  let w (i : I) (j : J) := ((row i).filter (fun x => (f x).1 = j)).card
  have row_mem {x : ((i : I) × Fin (a i))} {i : I} : x ∈ row i ↔ x.1 = i := by simp [row, slots, mem_sigma]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i j h
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨hx, hj⟩ := mem_filter.mp hx
    have h' := (mem_sigma.mp (hN x)).1
    simpa only [row_mem.mp hx, hj] using h'
  · intro i
    simpa [w, row, slots, card_sigma] using
      (sum_card_fiberwise_eq_card_filter (row i) univ (fun x => (f x).1))
  · intro j
    let U : Finset ((i : I) × Fin (a i)) := univ.filter (fun x => (f x).1 = j)
    have eqn (i : I) : w i j = (U.filter (fun x => x.1 = i)).card := by
      apply congrArg Finset.card
      ext x
      simp [U, row_mem, and_comm]
    calc
      (∑ i, w i j) = U.card := by
        simp only [eqn]
        simpa using (sum_card_fiberwise_eq_card_filter U univ (fun x => x.1))
      _ ≤ (col j).card := by
        apply card_le_card_of_injOn f _ hf.injOn
        intro x hx
        simpa [col, room, mem_sigma] using (mem_filter.mp hx).2
      _ = b j := by simp [col, room, card_sigma]

/-- Every feasible transport satisfies the cut condition, even when it may
deliver more than the source demand. -/
theorem cuts_of_transport {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (a : I → ℕ) (b : J → ℕ) (N : I → Finset J) (w : I → J → ℕ)
    (support : ∀ i j, w i j ≠ 0 → j ∈ N i)
    (rows : ∀ i, a i ≤ ∑ j, w i j) (cols : ∀ j, ∑ i, w i j ≤ b j)
    (P : Finset I) : ∑ i ∈ P, a i ≤ ∑ j ∈ P.biUnion N, b j := by
  classical
  calc
    _ ≤ ∑ i ∈ P, ∑ j, w i j := sum_le_sum fun i _ => rows i
    _ = ∑ i ∈ P, ∑ j ∈ P.biUnion N, w i j := by
      apply sum_congr rfl
      intro i hi
      symm
      exact sum_subset (subset_univ _) fun j _ hj =>
        by_contra fun hn => hj (mem_biUnion.mpr ⟨i, hi, support i j hn⟩)
    _ = ∑ j ∈ P.biUnion N, ∑ i ∈ P, w i j := sum_comm
    _ ≤ _ := sum_le_sum fun j _ => (sum_le_sum_of_subset (subset_univ P)).trans (cols j)

/-- If a union has a failed cut, at least one part fails whenever the two
parts have disjoint neighborhoods. -/
theorem cuts_of_inseparable {I J : Type*} [DecidableEq I] [DecidableEq J]
    (a : I → ℕ) (b : J → ℕ) (N : I → Finset J)
    (single : ∀ i, a i ≤ ∑ j ∈ N i, b j)
    (cluster : ∀ P : Finset I, 2 ≤ P.card →
      (∀ A ⊆ P, A.Nonempty → A ≠ P →
        ¬ Disjoint (A.biUnion N) ((P \ A).biUnion N)) →
      ∑ i ∈ P, a i ≤ ∑ j ∈ P.biUnion N, b j) :
    ∀ P : Finset I, ∑ i ∈ P, a i ≤ ∑ j ∈ P.biUnion N, b j := by
  classical
  intro P
  induction P using Finset.strongInductionOn
  rename_i P ih
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  by_cases one : P.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp one
    simpa using single i
  have two : 2 ≤ P.card := by have := card_pos.mpr hP; omega
  by_cases h : ∀ A ⊆ P, A.Nonempty → A ≠ P →
      ¬ Disjoint (A.biUnion N) ((P \ A).biUnion N)
  · exact cluster P two h
  push Not at h
  obtain ⟨A, ha, hne, hproper, hd⟩ := h
  have hA := ih A (Finset.ssubset_iff_subset_ne.mpr ⟨ha, hproper⟩)
  have hB := ih (P \ A) (sdiff_ssubset ha hne)
  have hu : A ∪ (P \ A) = P := union_sdiff_of_subset ha
  calc
    _ = (∑ i ∈ A, a i) + ∑ i ∈ P \ A, a i := by
      rw [← sum_union (show Disjoint A (P \ A) from disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx), hu]
    _ ≤ _ := add_le_add hA hB
    _ = _ := by rw [← sum_union hd, ← union_biUnion, hu]

/-- Shared targets force the color to be constant on each inseparable family. -/
theorem color_eq_of_inseparable {I J : Type*} [DecidableEq I] [DecidableEq J]
    (N : I → Finset J) (c : I → ℕ) (d : J → ℕ)
    (preserves : ∀ i j, j ∈ N i → c i = d j)
    (P : Finset I) (conn : ∀ Q ⊆ P, Q.Nonempty → Q ≠ P →
      ¬ Disjoint (Q.biUnion N) ((P \ Q).biUnion N))
    (s : I) (hs : s ∈ P) (t : I) (ht : t ∈ P) : c s = c t := by
  classical
  by_contra diff
  let Q := P.filter (fun i => c i = c s)
  have hsQ : s ∈ Q := mem_filter.mpr ⟨hs,rfl⟩
  have htQ : t ∉ Q := fun h => diff (mem_filter.mp h).2.symm
  apply conn Q (filter_subset _ _) ⟨s,hsQ⟩ (fun he => htQ (he ▸ ht))
  apply disjoint_left.mpr
  intro j hj hk
  obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
  obtain ⟨l,hl,hlj⟩ := mem_biUnion.mp hk
  obtain ⟨hlP,hlQ⟩ := mem_sdiff.mp hl
  exact hlQ (mem_filter.mpr ⟨hlP,
    (preserves l j hlj).trans ((preserves i j hij).symm.trans (mem_filter.mp hi).2)⟩)


/-- On two adjacent matching bands a low row can stay or move one place
right. A high row can stay or move one place left. -/
theorem row_move {n d : ℕ} (hm : n ≤ 2*d) {i j : Fin n}
    (hi : i.val + (d+1) < n ∨ d+1 ≤ i.val)
    (hj : j.val + d < n ∨ d ≤ j.val) :
    (Int.natAbs ((i.val : ℤ) - j.val) ≤ 1 ∧
     Int.natAbs (((if i.val+(d+1)<n then i.val+(d+1) else i.val-(d+1) : ℕ) : ℤ) -
        (if j.val+d<n then j.val+d else j.val-d : ℕ)) ≤ 1) ↔
    (if i.val+(d+1)<n then j.val = i.val ∨ j.val = i.val+1
     else i.val = j.val ∨ i.val = j.val+1) := by
  split_ifs <;> omega

/-- Every permitted bijection is increasing. The candidate bijection is
therefore unique and can be tested at the k sorted pairs. -/
theorem matching_iff_sorted {n d k : ℕ} (hm : n ≤ 2*d) {S T : Finset (Fin n)}
    (hs : S.card = k) (ht : T.card = k)
    (activeS : ∀ i ∈ S, i.val+(d+1)<n ∨ d+1 ≤ i.val)
    (activeT : ∀ j ∈ T, j.val+d<n ∨ d ≤ j.val) :
    (∃ p : S ≃ T, ∀ i : S,
      Int.natAbs ((i.val.val : ℤ) - (p i).val.val) ≤ 1 ∧
      Int.natAbs (((if i.val.val+(d+1)<n then i.val.val+(d+1) else i.val.val-(d+1) : ℕ) : ℤ) -
        (if (p i).val.val+d<n then (p i).val.val+d else (p i).val.val-d : ℕ)) ≤ 1) ↔
    (∀ t : Fin k,
      let i := S.orderEmbOfFin hs t
      let j := T.orderEmbOfFin ht t
      if i.val+(d+1)<n then j.val = i.val ∨ j.val = i.val+1
      else i.val = j.val ∨ i.val = j.val+1) := by
  let E := S.orderIsoOfFin hs
  let F := T.orderIsoOfFin ht
  constructor
  · rintro ⟨p,hp⟩
    have loc (i : S) := (row_move hm (activeS i i.2) (activeT (p i) (p i).2)).mp (hp i)
    have mon : StrictMono (fun t : Fin k => (p (E t)).val) := by
      intro x y hxy
      have hlt : (E x).val.val < (E y).val.val := E.strictMono hxy
      have hne : (p (E x)).val.val ≠ (p (E y)).val.val := by
        intro he
        exact hxy.ne (E.injective (p.injective (Subtype.ext (Fin.ext he))))
      have hx := loc (E x)
      have hy := loc (E y)
      have ax := activeS (E x) (E x).2
      have ay := activeS (E y) (E y).2
      change (p (E x)).val.val < (p (E y)).val.val
      split_ifs at hx hy <;> omega
    have eqn := T.orderEmbOfFin_unique ht (fun t => (p (E t)).2) mon
    intro t
    have h : (p (E t)).val = T.orderEmbOfFin ht t := congrFun eqn t
    have he : (E t).val = S.orderEmbOfFin hs t := rfl
    simpa only [h, he] using loc (E t)
  · intro h
    let p := E.symm.toEquiv.trans F.toEquiv
    refine ⟨p, fun i => (row_move hm (activeS i i.2) (activeT (p i) (p i).2)).mpr ?_⟩
    have hs' : S.orderEmbOfFin hs (E.symm i) = i.val := congrArg Subtype.val (E.apply_symm_apply i)
    have ht' : T.orderEmbOfFin ht (E.symm i) = (p i).val := rfl
    simpa only [hs', ht'] using h (E.symm i)


private theorem run_growth {k : ℕ} (f : Fin k → ℕ) (inc : StrictMono f) :
    ∀ (a b : Fin k), a ≤ b → f a + b.val ≤ f b + a.val := by
  cases k with
  | zero => intro a; exact Fin.elim0 a
  | succ k =>
    intro a b hab
    induction b using Fin.induction with
    | zero => have he : a = 0 := le_antisymm hab (Fin.zero_le _)
              subst a
              exact le_rfl
    | succ b ih =>
      by_cases he : a = b.succ
      · subst a; omega
      have lt : a ≤ b.castSucc := by
        rw [Fin.le_def] at hab ⊢
        have neq : a.val ≠ b.succ.val := fun eq => he (Fin.ext eq)
        simp only [Fin.val_succ, Fin.val_castSucc] at *
        omega
      have prev := ih lt
      have next := inc (show b.castSucc < b.succ from Fin.castSucc_lt_succ)
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega

/-- A consecutive run of low endpoints has exactly k+1 possible images.
The threshold is the number of endpoints that stay; the rest move right. -/
theorem run_threshold {k start : ℕ} (f : Fin k → ℕ) (inc : StrictMono f)
    (step : ∀ i, f i = start+i.val ∨ f i = start+i.val+1) :
    ∃! h : Fin (k+1), ∀ i : Fin k,
      f i = start+i.val+(if i.val<h.val then 0 else 1) := by
  classical
  have leftward (i j : Fin k) (hij : i ≤ j) (hj : f j = start+j.val) :
      f i = start+i.val := by
    have := run_growth f inc i j hij
    rcases step i with h | h <;> omega
  let U := univ.filter (fun i : Fin k => f i = start+i.val)
  have bound : U.card ≤ k := by simpa using (card_le_univ U)
  have test (i : Fin k) : f i = start+i.val ↔ i.val < U.card := by
    constructor
    · intro hi
      have sub : Iic i ⊆ U := fun j hj => mem_filter.mpr
        ⟨mem_univ _, leftward j i (mem_Iic.mp hj) hi⟩
      have hc := card_le_card sub
      rw [Fin.card_Iic] at hc
      omega
    · intro hi
      by_contra hn
      have sub : U ⊆ Iio i := by
        intro j hj
        exact mem_Iio.mpr (lt_of_not_ge (fun h => hn (leftward i j h (mem_filter.mp hj).2)))
      have hc := card_le_card sub
      rw [Fin.card_Iio] at hc
      omega
  let h : Fin (k+1) := ⟨U.card, by omega⟩
  refine ⟨h, ?_, ?_⟩
  · intro i
    change f i = start+i.val+(if i.val<U.card then 0 else 1)
    split_ifs with hi
    · simpa using (test i).2 hi
    · rcases step i with he | he
      · exact (hi ((test i).1 he)).elim
      · exact he
  · intro h' hh
    apply Fin.ext
    change h'.val = U.card
    by_contra hn
    by_cases hlt : h'.val < U.card
    · let i : Fin k := ⟨h'.val, by omega⟩
      have hf := hh i
      have he := (test i).2 (show i.val < U.card from hlt)
      simp only [i, lt_self_iff_false, if_false] at hf
      dsimp only [i] at he
      omega
    · have hgt : U.card < h'.val := by omega
      let i : Fin k := ⟨U.card, by have := h'.isLt; omega⟩
      have hf := hh i
      have he := (test i).1 (by simpa [i, hgt] using hf)
      exact (Nat.lt_irrefl _ he).elim

/-- All thresholds occur. This gives the exact number of ways to match a
run without enumerating its row permutations. -/
theorem run_choices (k start : ℕ) : Nonempty
    (Fin (k+1) ≃ {f : Fin k → ℕ // StrictMono f ∧
      ∀ i, f i = start+i.val ∨ f i = start+i.val+1}) := by
  let F (h : Fin (k+1)) (i : Fin k) := start+i.val+(if i.val<h.val then 0 else 1)
  have ok (h : Fin (k+1)) : StrictMono (F h) ∧ ∀ i, F h i = start+i.val ∨ F h i = start+i.val+1 := by
    constructor
    · intro i j hij
      have hij' : i.val < j.val := hij
      dsimp only [F]
      split_ifs <;> omega
    · intro i
      dsimp only [F]
      split_ifs <;> omega
  let pack (h : Fin (k+1)) := (⟨F h, ok h⟩ : {f : Fin k → ℕ // StrictMono f ∧
    ∀ i, f i = start+i.val ∨ f i = start+i.val+1})
  refine ⟨Equiv.ofBijective pack ⟨?_, ?_⟩⟩
  · intro h j he
    have hu := run_threshold (F h) (ok h).1 (ok h).2
    exact hu.unique (show ∀ i, F h i = F h i from fun _ => rfl)
      (show ∀ i, F h i = F j i from fun i =>
        congrFun (congrArg Subtype.val he) i)
  · intro f
    obtain ⟨h, hh, _⟩ := run_threshold f.val f.2.1 f.2.2
    exact ⟨h, Subtype.ext (funext fun i => (hh i).symm)⟩


/-- The individual marked minor has enough neighboring capacity. -/
def H1 : Prop :=
  ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → n ≤ 2*d →
  f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
  (∀ i, r < i → i < n → f i = i) → f d = r → f (d+1) < r →
  ∀ k, 2 ≤ k → k ≤ 2*(n-(d+1)) →
  let B (e : ℕ) := univ.filter (fun i : Fin n => i.val + e < n ∨ e ≤ i.val)
  let X := (B (d+1)).powersetCard k
  let Y := (B d).powersetCard k
  let A := toeplitzMatrix n (fun x => if x = d then f (d+1) else f x)
  let M (e : ℕ) (S : Finset (Fin n)) : ℤ := ∑ σ : Equiv.Perm (Fin n),
    if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
      ∏ i ∈ Sᶜ, A i (σ i) else 0
  let N (S : X) : Finset Y := univ.filter fun T => ∀ t : Fin k,
    let i := S.val.orderEmbOfFin (mem_powersetCard.mp S.2).2 t
    let j := T.val.orderEmbOfFin (mem_powersetCard.mp T.2).2 t
    if i.val+(d+1)<n then j.val = i.val ∨ j.val = i.val+1
    else i.val = j.val ∨ i.val = j.val+1
  ∀ S : X, (M (d+1) S.val).toNat ≤ ∑ T ∈ N S, (M d T.val).toNat

/-- Only test families connected by shared target minors. -/
def H2 : Prop :=
  ∀ (n r d : ℕ) (f : ℕ → ℕ), 6 < n → 1 ≤ d → d < r → r < n → n ≤ 2*d →
  f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
  (∀ i, r < i → i < n → f i = i) → f d = r → f (d+1) < r →
  ∀ k, 2 ≤ k → k ≤ 2*(n-(d+1)) →
  let B (e : ℕ) := univ.filter (fun i : Fin n => i.val + e < n ∨ e ≤ i.val)
  let X := (B (d+1)).powersetCard k
  let Y := (B d).powersetCard k
  let A := toeplitzMatrix n (fun x => if x = d then f (d+1) else f x)
  let M (e : ℕ) (S : Finset (Fin n)) : ℤ := ∑ σ : Equiv.Perm (Fin n),
    if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
      ∏ i ∈ Sᶜ, A i (σ i) else 0
  let N (S : X) : Finset Y := univ.filter fun T => ∀ t : Fin k,
    let i := S.val.orderEmbOfFin (mem_powersetCard.mp S.2).2 t
    let j := T.val.orderEmbOfFin (mem_powersetCard.mp T.2).2 t
    if i.val+(d+1)<n then j.val = i.val ∨ j.val = i.val+1
    else i.val = j.val ∨ i.val = j.val+1
  let low (S : X) := (univ.filter fun t : Fin k =>
    (S.val.orderEmbOfFin (mem_powersetCard.mp S.2).2 t).val+(d+1)<n).card
  ∀ P : Finset X, 2 ≤ P.card →
    (∀ S ∈ P, ∀ T ∈ P, low S = low T) →
    (∀ Q ⊆ P, Q.Nonempty → Q ≠ P → ¬ Disjoint (Q.biUnion N) ((P \ Q).biUnion N)) →
    ∑ S ∈ P, (M (d+1) S.val).toNat ≤ ∑ T ∈ P.biUnion N, (M d T.val).toNat

theorem main : H1 → H2 → OMA.R_oeis_a085807_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n r d f hn hd hdr hr hm hz hb hfix hfd hnext
  dsimp only
  intro k hk hk'
  let B (e : ℕ) := univ.filter (fun i : Fin n => i.val + e < n ∨ e ≤ i.val)
  let X := (B (d+1)).powersetCard k
  let Y := (B d).powersetCard k
  let A := toeplitzMatrix n (fun x => if x = d then f (d+1) else f x)
  let M (e : ℕ) (S : Finset (Fin n)) : ℤ := ∑ σ : Equiv.Perm (Fin n),
    if ∀ i ∈ S, Int.natAbs ((i.val : ℤ) - (σ i).val) = e then
      ∏ i ∈ Sᶜ, A i (σ i) else 0
  let N (S : X) : Finset Y := univ.filter fun T => ∀ t : Fin k,
    let i := S.val.orderEmbOfFin (mem_powersetCard.mp S.2).2 t
    let j := T.val.orderEmbOfFin (mem_powersetCard.mp T.2).2 t
    if i.val+(d+1)<n then j.val = i.val ∨ j.val = i.val+1
    else i.val = j.val ∨ i.val = j.val+1
  let a (S : X) := (M (d+1) S.val).toNat
  let b (T : Y) := (M d T.val).toNat
  let low (S : X) := (univ.filter fun t : Fin k =>
    (S.val.orderEmbOfFin (mem_powersetCard.mp S.2).2 t).val+(d+1)<n).card
  let low' (T : Y) := (univ.filter fun t : Fin k =>
    (T.val.orderEmbOfFin (mem_powersetCard.mp T.2).2 t).val+d<n).card
  have preserves (S : X) (T : Y) (h : T ∈ N S) : low S = low' T := by
    apply congrArg Finset.card
    ext t
    simp only [mem_filter, mem_univ, true_and]
    let i := S.val.orderEmbOfFin (mem_powersetCard.mp S.2).2 t
    let j := T.val.orderEmbOfFin (mem_powersetCard.mp T.2).2 t
    change i.val+(d+1)<n ↔ j.val+d<n
    have src := (mem_filter.mp ((mem_powersetCard.mp S.2).1
      (S.val.orderEmbOfFin_mem (mem_powersetCard.mp S.2).2 t))).2
    change i.val+(d+1)<n ∨ d+1 ≤ i.val at src
    have hstep := (mem_filter.mp h).2 t
    change (if i.val+(d+1)<n then j.val = i.val ∨ j.val = i.val+1
      else i.val = j.val ∨ i.val = j.val+1) at hstep
    split_ifs at hstep <;> omega
  have cuts := cuts_of_inseparable a b N
    (h1 n r d f hn hd hdr hr hm hz hb hfix hfd hnext k hk hk')
    (fun P hP conn => h2 n r d f hn hd hdr hr hm hz hb hfix hfd hnext k hk hk' P hP
      (color_eq_of_inseparable N low low' preserves P conn) conn)
  obtain ⟨w, support, rows, cols⟩ := transport_of_cuts a b N cuts
  let W (S T : Finset (Fin n)) : ℤ :=
    if hs : S ∈ X then if ht : T ∈ Y then (w ⟨S,hs⟩ ⟨T,ht⟩ : ℤ) else 0 else 0
  have onSets (S : X) (T : Y) : W S.val T.val = (w S T : ℤ) := by simp [W, S.2, T.2]
  have pos (e : ℕ) (S : Finset (Fin n)) : 0 ≤ M e S := by
    apply sum_nonneg
    intro σ _
    split
    · exact prod_nonneg fun i _ => Int.natCast_nonneg _
    · exact le_rfl
  refine ⟨W, ?_, ?_, ?_⟩
  · intro S hs T ht
    let s : X := ⟨S,hs⟩
    let t : Y := ⟨T,ht⟩
    rw [show W S T = (w s t : ℤ) from onSets s t]
    refine ⟨Int.natCast_nonneg _, fun h => ?_⟩
    have hnbr := (mem_filter.mp (support s t (by exact_mod_cast h))).2
    apply (matching_iff_sorted hm (mem_powersetCard.mp s.2).2 (mem_powersetCard.mp t.2).2
      (fun i hi => (mem_filter.mp ((mem_powersetCard.mp s.2).1 hi)).2)
      (fun j hj => (mem_filter.mp ((mem_powersetCard.mp t.2).1 hj)).2)).mpr hnbr
  · intro S hs
    let s : X := ⟨S,hs⟩
    change M (d+1) S ≤ ∑ T ∈ Y, W S T
    rw [← sum_coe_sort]
    calc
      _ = (a s : ℤ) := (Int.toNat_of_nonneg (pos (d+1) S)).symm
      _ = ∑ T : Y, (w s T : ℤ) := by exact_mod_cast (rows s).symm
      _ ≤ _ := le_of_eq (sum_congr rfl fun T _ => (onSets s T).symm)
  · intro T ht
    let t : Y := ⟨T,ht⟩
    change ∑ S ∈ X, W S T ≤ M d T
    rw [← sum_coe_sort]
    calc
      _ = ∑ S : X, (w S t : ℤ) := sum_congr rfl fun S _ => onSets S t
      _ ≤ (b t : ℤ) := by exact_mod_cast cols t
      _ = _ := Int.toNat_of_nonneg (pos d T)

end OMA.R_oeis_a085807_R1_H2_R1_H2_R1
