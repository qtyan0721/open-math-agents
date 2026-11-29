import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose

/-!
# Sharp separation of arithmetic progressions in geometric blocks

For integers `3 ≤ k ≤ q` and `a < b ≤ a*q`, this file determines precisely when
an increasing `k`-term arithmetic progression in the union of `(a*q^j,b*q^j]`
must lie in a single block. If the condition fails, blocks 1 and 2 suffice for
a counterexample. The scale endpoints are open on the left and closed on the right.

The application `sum_maxCard_le` uses the pinned `Set.IsAPOfLengthFree.maxCard`
from `formal-conjectures`. The positive-step and extremizer auxiliary facts
are also used in the Left to Solve reduction `Erdos142.erdos_142.variants.lower.R3`
by @mucoucah. Its special geometric blocks have `(q,a,b) = (4,4,5)`.
-/

namespace Erdos142Packing

/-- The integer points of `(a*q^j,b*q^j]`. -/
def InBlock (a b q j x : Nat) : Prop := a * q ^ j < x ∧ x ≤ b * q ^ j

/-- Any assignment of block indices to the terms of a positive-step progression
is constant on its first `k` terms. The blocks in the theorem are disjoint. -/
def NoCrossing (k q a b : Nat) : Prop :=
  ∀ (x d : Nat) (label : Nat → Nat), 0 < d →
    (∀ i < k, InBlock a b q (label i) (x + i * d)) →
    ∀ i < k, label i = label 0

private theorem separated_endpoints {a b q i j w : Nat} (hq : 0 < q)
    (hw : w * b ≤ a * q) (hij : i < j) : w * (b * q ^ i) ≤ a * q ^ j := by
  calc
    w * (b * q ^ i) = (w * b) * q ^ i := (Nat.mul_assoc ..).symm
    _ ≤ (a * q) * q ^ i := Nat.mul_le_mul_right _ hw
    _ = a * q ^ (i + 1) := by rw [Nat.pow_succ', Nat.mul_assoc]
    _ ≤ a * q ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hij)

/-- For disjoint geometric blocks, ordered points have ordered block indices. -/
theorem InBlock.index_mono {a b q i j x y : Nat} (hq : 0 < q) (hs : b ≤ a * q)
    (hx : InBlock a b q i x) (hy : InBlock a b q j y) (hxy : x ≤ y) : i ≤ j := by
  apply Nat.le_of_not_gt
  intro hji
  have h := separated_endpoints (w := 1) hq (by simpa using hs) hji
  simp only [Nat.one_mul] at h
  exact (Nat.not_lt_of_ge (Nat.le_trans hxy (Nat.le_trans hy.2 h))) hx.1

private theorem same_label_of_le_double {a b q i j x y : Nat}
    (hq : 0 < q) (hsep : 2 * b ≤ a * q) (hx : InBlock a b q i x)
    (hy : InBlock a b q j y) (hxy : x ≤ y) (hdouble : y ≤ 2 * x) : i = j := by
  have hij := InBlock.index_mono hq (by omega : b ≤ a * q) hx hy hxy
  apply Nat.le_antisymm hij
  apply Nat.le_of_not_gt
  intro hlt
  have h := separated_endpoints hq hsep hlt
  have hx' := Nat.mul_le_mul_left 2 hx.2
  have hy' := hy.1
  omega

private theorem sufficient {t q a b : Nat} (hq : t + 2 ≤ q) (hs : b ≤ a * q)
    (hbound : (q + t) * b ≤ (t + 1) * (a * q)) : NoCrossing (t + 2) q a b := by
  let g := a * q - b
  have hsplit : a * q = b + g := by dsimp [g]; omega
  have hwidth : q * b ≤ b + (t + 1) * g := by
    rw [hsplit, Nat.mul_add, Nat.add_mul q, Nat.add_one_mul t b] at hbound
    omega
  have hdilate := Nat.mul_le_mul_right b hq
  have hscaled : (t + 1) * b ≤ (t + 1) * g := by
    rw [show t + 2 = (t + 1) + 1 by omega, Nat.add_one_mul] at hdilate
    omega
  have hbg := Nat.le_of_mul_le_mul_left hscaled (by omega)
  have hsep : 2 * b ≤ a * q := by omega
  have hwidth' : b * q ≤ a * q + t * g := by
    rw [Nat.add_one_mul] at hwidth
    rw [Nat.mul_comm b q]
    omega
  intro x d label hd hmem
  have htail (n : Nat) (hn : n + 1 < t + 2) : label (n + 1) = label 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hmul := Nat.mul_le_mul_right d (show 1 ≤ n + 1 by omega)
      simp only [Nat.one_mul] at hmul
      have hstep := Nat.add_one_mul (n + 1) d
      have he := same_label_of_le_double (by omega) hsep (hmem (n + 1) (by omega))
        (hmem (n + 1 + 1) hn) (by omega) (by omega)
      exact he.symm.trans (ih (by omega))
  have hfirst : InBlock a b q (label 0) x := by simpa using hmem 0 (by omega)
  have hsecond : InBlock a b q (label 1) (x + d) := by simpa using hmem 1 (by omega)
  have horder := InBlock.index_mono (by omega) hs hfirst hsecond (by omega)
  have h01 : label 0 = label 1 := by
    apply Nat.le_antisymm horder
    apply Nat.le_of_not_gt
    intro hlt
    cases hlabel : label 1 with
    | zero => omega
    | succ j =>
      have hold : x ≤ b * q ^ j := Nat.le_trans hfirst.2
        (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega) (by omega)))
      have hlo := hsecond.1
      rw [hlabel, Nat.pow_succ', ← Nat.mul_assoc, hsplit, Nat.add_mul] at hlo
      have hdgap : g * q ^ j < d := by omega
      have hl := (hmem (t + 1) (by omega)).2
      rw [htail t (by omega), hlabel, Nat.pow_succ', ← Nat.mul_assoc, Nat.add_one_mul] at hl
      have htop := Nat.mul_le_mul_right (q ^ j) hwidth'
      rw [Nat.add_mul, hsplit, Nat.add_mul] at htop
      have hspan := Nat.mul_le_mul_left t (Nat.le_of_lt hdgap)
      rw [← Nat.mul_assoc] at hspan
      omega
  intro i hi
  cases i with
  | zero => rfl
  | succ n => exact (htail n hi).trans h01.symm

/-- Outside the safe range, take the last point of block 1 and then the first
point of block 2. The remaining terms of that same progression fit into block 2. -/
private theorem necessary {t q a b : Nat} (hq : t + 2 ≤ q) (hab : a < b)
    (hs : b ≤ a * q) (hfree : NoCrossing (t + 2) q a b) :
    (q + t) * b ≤ (t + 1) * (a * q) := by
  apply Nat.le_of_not_gt
  intro hbad
  let g := a * q - b
  have hsplit : a * q = b + g := by dsimp [g]; omega
  have hslack : b + (t + 1) * g + 1 ≤ q * b := by
    rw [hsplit, Nat.mul_add, Nat.add_mul q, Nat.add_one_mul t b] at hbad
    omega
  let x := b * q
  let d := g * q + 1
  let label (i : Nat) := if i = 0 then 1 else 2
  have hfirst : InBlock a b q 1 x := by
    simp only [InBlock, x, Nat.pow_one]
    exact ⟨Nat.mul_lt_mul_of_pos_right hab (by omega), Nat.le_refl _⟩
  have hy : x + d = a * q ^ 2 + 1 := by
    change b * q + (g * q + 1) = _
    rw [show a * q ^ 2 = (a * q) * q by rw [Nat.pow_succ, Nat.pow_one, Nat.mul_assoc],
      hsplit, Nat.add_mul]
    omega
  have hlast : x + (t + 1) * d ≤ b * q ^ 2 := by
    have h := Nat.mul_le_mul_right q hslack
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h
    change b * q + (t + 1) * (g * q + 1) ≤ b * q ^ 2
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    rw [show b * q ^ 2 = (q * b) * q by rw [Nat.pow_succ, Nat.pow_one, Nat.mul_comm q b, Nat.mul_assoc]]
    omega
  have hmem (i : Nat) (hi : i < t + 2) : InBlock a b q (label i) (x + i * d) := by
    by_cases hiz : i = 0
    · subst i; simpa [label] using hfirst
    · have hlow := Nat.mul_le_mul_right d (show 1 ≤ i by omega)
      have hhigh := Nat.mul_le_mul_right d (show i ≤ t + 1 by omega)
      simp only [Nat.one_mul] at hlow
      simp only [label, if_neg hiz, InBlock]
      exact ⟨by omega, by omega⟩
  have hc := hfree x d label (by dsimp [d]; omega) hmem 1 (by omega)
  simp [label] at hc

/-- The sharp criterion for the absence of progressions crossing block boundaries. -/
theorem noCrossing_iff {k q a b : Nat} (hk : 3 ≤ k) (hq : k ≤ q)
    (hab : a < b) (hs : b ≤ a * q) :
    NoCrossing k q a b ↔ (q + (k - 2)) * b ≤ (k - 1) * (a * q) := by
  let t := k - 2
  have hk' : k = t + 2 := by dsimp [t]; omega
  have hk1 : k - 1 = t + 1 := by omega
  change NoCrossing k q a b ↔ (q + t) * b ≤ (k - 1) * (a * q)
  rw [hk1, hk']
  exact ⟨necessary (by omega) hab hs, sufficient (by omega) hs⟩

/-- Overlapping windows show that confinement of a shorter progression implies
confinement of every longer one. -/
theorem NoCrossing.of_le_length {k l q a b : Nat} (h : NoCrossing k q a b)
    (hk : 2 ≤ k) (hl : k ≤ l) : NoCrossing l q a b := by
  induction l, hl using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    intro x d label hd hm i hi
    have hleft := ih x d label hd (fun t ht => hm t (by omega))
    have htail (t : Nat) (ht : t < n) : InBlock a b q (label (t + 1)) (x + d + t * d) := by
      simpa only [Nat.add_one_mul, Nat.add_right_comm, Nat.add_assoc, Nat.add_comm d]
        using hm (t + 1) (by omega)
    have hright := ih (x + d) d (fun t => label (t + 1)) hd htail
    cases i with
    | zero => rfl
    | succ t => exact (hright t (by omega)).trans (hleft 1 (by omega))

private noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

/-- The explicit positive-step formulation of the upstream predicate on `ℕ`. -/
private theorem free_iff {S : Set ℕ} {k : ℕ} (hk : 1 < k) :
    S.IsAPOfLengthFree k ↔ ¬ ∃ x d : ℕ, 0 < d ∧ ∀ i < k, x + i * d ∈ S := by
  have hlt : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro h ⟨x, d, hd, hm⟩
    let f (i : ℕ) := x + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun _ _ e =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e)
    have hc : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hs : (T : Set ℕ) ⊆ S := by
      rintro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact hm i (Finset.mem_range.mp hi)
    apply hlt.not_ge (h _ hs ?_)
    refine ⟨x, d, by simp [hc], ?_⟩
    ext y
    simp [T, f]
  · intro h T hs hap
    obtain ⟨x, d, hc, he⟩ := hap
    have hm (i : ℕ) (hi : i < k) : x + i * d ∈ T := by
      rw [he]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    by_cases hd : 0 < d
    · exact (h ⟨x, d, hd, fun i hi => hs (hm i hi)⟩).elim
    · have hzero : d = 0 := by omega
      have hsingleton : T = {x} := by
        ext y
        rw [he, hzero]
        simp [eq_comm]
        exact fun _ => ⟨0, by omega⟩
      simpa [hsingleton] using hc.symm.le

/-- Public bridge from the registry predicate to increasing natural-number runs. -/
theorem free_iff_no_positive_run {S : Set ℕ} {k : ℕ} (hk : 1 < k) :
    S.IsAPOfLengthFree k ↔ ¬ ∃ x d : ℕ, 0 < d ∧ ∀ i < k, x + i*d ∈ S :=
  free_iff hk

private theorem max_attained {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  let C : Set ℕ := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have he : C.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, (free_iff hk).2 ?_, rfl⟩
    rintro ⟨x, d, hd, hm⟩
    simpa using hm 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro n ⟨S, hS, _, rfl⟩
    exact Finset.card_le_card hS
  obtain ⟨S, hS, hf, hc⟩ := Nat.sSup_mem he hb
  exact ⟨S, hS, hf, hc⟩

private theorem card_le_max {k N : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Finset.Icc 1 N) (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hs, hf, rfl⟩
  refine ⟨(Finset.Icc 1 N).card, ?_⟩
  rintro n ⟨U, hU, _, rfl⟩
  exact Finset.card_le_card hU

/-- If each block contains its own progression-free set, the union is free.
The subsets are arbitrary; they can be finite or infinite as a family. -/
theorem free_union_of_noCrossing {k q a b : ℕ} (hk : 1 < k) (h : NoCrossing k q a b)
    (S : ℕ → Set ℕ) (hs : ∀ j x, x ∈ S j → InBlock a b q j x)
    (hf : ∀ j, (S j).IsAPOfLengthFree k) : (⋃ j, S j).IsAPOfLengthFree k := by
  apply (free_iff hk).2
  rintro ⟨x, d, hd, hm⟩
  have hex (i : ℕ) (hi : i < k) : ∃ j, x + i * d ∈ S j := Set.mem_iUnion.mp (hm i hi)
  choose! label hl using hex
  have hc := h x d label hd (fun i hi => hs _ _ (hl i hi))
  apply (free_iff hk).1 (hf (label 0))
  exact ⟨x, d, hd, fun i hi => hc i hi ▸ hl i hi⟩

/-- The geometric blocks give a finite-scale lower bound for the actual extremal
function of Erdős 142. Translating the whole union to start at 1 saves `a`
points of ambient length. -/
theorem sum_maxCard_le {k q a b : ℕ} (hk : 1 < k) (hq : 0 < q)
    (hab : a ≤ b) (hs : b ≤ a * q) (h : NoCrossing k q a b) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), Set.IsAPOfLengthFree.maxCard k ((b - a) * q ^ j) ≤
      Set.IsAPOfLengthFree.maxCard k (b * q ^ J - a) := by
  classical
  choose B hB hfree hcard using fun j => max_attained hk ((b - a) * q ^ j)
  let U (j : ℕ) := (B j).image (fun x => a * q ^ j + x)
  have hbounds (j : ℕ) {x : ℕ} (hx : x ∈ U j) : InBlock a b q j x := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hB j hy)
    have hwidth := Nat.mul_sub_right_distrib b a (q ^ j)
    have hab' := Nat.mul_le_mul_right (q ^ j) hab
    exact ⟨by omega, by omega⟩
  have hUfree (j : ℕ) : (U j : Set ℕ).IsAPOfLengthFree k := by
    apply (free_iff hk).2
    rintro ⟨x, d, hd, hm⟩
    have h0 : x ∈ U j := by simpa using hm 0 (by omega)
    have hstart := (hbounds j h0).1
    apply (free_iff hk).1 (hfree j)
    refine ⟨x - a * q ^ j, d, hd, fun i hi => ?_⟩
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (hm i hi)
    change a * q ^ j + y = x + i * d at he
    rwa [show x - a * q ^ j + i * d = y by omega]
  let I := Finset.range (J + 1)
  let W := I.biUnion U
  have hWfree : (W : Set ℕ).IsAPOfLengthFree k := by
    have hsub : (W : Set ℕ) ⊆ ⋃ j, (U j : Set ℕ) := by
      intro x hx
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    exact fun t ht => free_union_of_noCrossing hk h (fun j => (U j : Set ℕ))
      (fun j _ hx => hbounds j hx) hUfree t (ht.trans hsub)
  have hWbounds {x : ℕ} (hx : x ∈ W) : a < x ∧ x ≤ b * q ^ J := by
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    have hbj := hbounds j hxj
    have hle : j ≤ J := by have := Finset.mem_range.mp hj; omega
    have hpos : 1 ≤ q ^ j := Nat.pow_pos hq
    have hsmall := Nat.mul_le_mul_left a hpos
    simp only [Nat.mul_one] at hsmall
    exact ⟨lt_of_le_of_lt hsmall hbj.1, le_trans hbj.2
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hle))⟩
  let T := W.image (fun x => x - a)
  have hTsub : T ⊆ Finset.Icc 1 (b * q ^ J - a) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hlo, hhi⟩ := hWbounds hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hTfree : (T : Set ℕ).IsAPOfLengthFree k := by
    apply (free_iff hk).2
    rintro ⟨x, d, hd, hm⟩
    apply (free_iff hk).1 hWfree
    refine ⟨a + x, d, hd, fun i hi => ?_⟩
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (hm i hi)
    have hlo := (hWbounds hy).1
    change y - a = x + i * d at he
    rwa [show a + x + i * d = y by omega]
  have hinj : Set.InjOn (fun x : ℕ => x - a) W := by
    intro x hx y hy hxy
    have hx' := (hWbounds hx).1
    have hy' := (hWbounds hy).1
    change x - a = y - a at hxy
    omega
  have hdis : (I : Set ℕ).PairwiseDisjoint U := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hi := hbounds i hxi
    have hj := hbounds j hxj
    exact hij (Nat.le_antisymm (InBlock.index_mono hq hs hi hj le_rfl)
      (InBlock.index_mono hq hs hj hi le_rfl))
  calc
    _ = ∑ j ∈ I, (U j).card := by
      apply Finset.sum_congr rfl
      intro j _
      have he : Function.Injective (fun x : ℕ => a * q ^ j + x) := fun _ _ => Nat.add_left_cancel
      simpa only [U, Finset.card_image_of_injective _ he] using (hcard j).symm
    _ = W.card := (Finset.card_biUnion hdis).symm
    _ = T.card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_max hTsub hTfree

/-- The four-term threshold is attained exactly by `(n*4^j,2*n*4^j]`.
It also confines every longer progression. -/
theorem four_scale_bound {k n : ℕ} (hk : 4 ≤ k) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), Set.IsAPOfLengthFree.maxCard k (n * 4 ^ j) ≤
      Set.IsAPOfLengthFree.maxCard k (2 * n * 4 ^ J - n) := by
  have h4 : NoCrossing 4 4 n (2 * n) :=
    sufficient (t := 2) (by decide) (by omega) (by omega)
  have hall := h4.of_le_length (by decide) hk
  simpa only [show 2 * n - n = n by omega] using
    sum_maxCard_le (by omega : 1 < k) (by decide : 0 < 4) (by omega : n ≤ 2 * n)
      (by omega : 2 * n ≤ n * 4) hall J

/-- In particular two arbitrary four-AP-free extremizers of lengths `n` and
`4*n` fit into a progression-free set in `[1,7*n]`. This holds for all `k ≥ 4`. -/
theorem seven_mul_bound {k n : ℕ} (hk : 4 ≤ k) :
    Set.IsAPOfLengthFree.maxCard k n + Set.IsAPOfLengthFree.maxCard k (4 * n) ≤
      Set.IsAPOfLengthFree.maxCard k (7 * n) := by
  have h := four_scale_bound (n := n) hk 1
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
    pow_zero, pow_one, Nat.mul_one, Nat.mul_comm n 4, show 2 * n * 4 - n = 7 * n by omega] using h

/-- A positive-step progression with `u+1` terms in `[1,m]`, followed by `v+1`
terms in `[m+g+1,m+g+n]`. Monotonicity makes the four endpoint tests enough. -/
def MixedRun (k m n g : ℕ) : Prop :=
  ∃ u v x d : ℕ, k = u + v + 2 ∧ 0 < d ∧ 0 < x ∧ x + u * d ≤ m ∧
    m + g < x + u * d + d ∧ x + u * d + d + v * d ≤ m + g + n

/-- Exact length criterion for a progression meeting both integer intervals.
Equality at the upper threshold is attained using common difference `g+1`. -/
theorem mixedRun_iff {k m n g : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hn : 0 < n) :
    MixedRun k m n g ↔ k ≤ 2 + (m - 1) / (g + 1) + (n - 1) / (g + 1) := by
  have hg : 0 < g + 1 := by omega
  constructor
  · rintro ⟨u, v, x, d, he, _, hx, hleft, hjump, hright⟩
    have hstep : g + 1 ≤ d := by omega
    have hu : u ≤ (m - 1) / (g + 1) := by
      apply (Nat.le_div_iff_mul_le hg).2
      exact (Nat.mul_le_mul_left u hstep).trans (by omega)
    have hv : v ≤ (n - 1) / (g + 1) := by
      apply (Nat.le_div_iff_mul_le hg).2
      exact (Nat.mul_le_mul_left v hstep).trans (by omega)
    omega
  · intro h
    let u := min (k - 2) ((m - 1) / (g + 1))
    let v := k - 2 - u
    have hu : u ≤ (m - 1) / (g + 1) := min_le_right ..
    have hv : v ≤ (n - 1) / (g + 1) := by
      by_cases hsmall : k - 2 ≤ (m - 1) / (g + 1)
      · simp [v, u, Nat.min_eq_left hsmall]
      · have hbig : (m - 1) / (g + 1) ≤ k - 2 := by omega
        simp only [v, u, Nat.min_eq_right hbig]
        omega
    have he : k = u + v + 2 := by dsimp [v, u]; omega
    have hl := (Nat.le_div_iff_mul_le hg).1 hu
    have hr := (Nat.le_div_iff_mul_le hg).1 hv
    refine ⟨u, v, m - u * (g + 1), g + 1, he, hg, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem split_two_intervals {k m n g x d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (hs : ¬ MixedRun k m n g)
    (hm : ∀ i < k, (0 < x + i * d ∧ x + i * d ≤ m) ∨
      (m + g < x + i * d ∧ x + i * d ≤ m + g + n)) :
    (∀ i < k, x + i * d ≤ m) ∨ (∀ i < k, m + g < x + i * d) := by
  by_cases hlast : x + (k - 1) * d ≤ m
  · left
    intro i hi
    have h := Nat.mul_le_mul_right d (show i ≤ k - 1 by omega)
    omega
  by_cases hx : m < x
  · right
    intro i hi
    exact ((hm i hi).resolve_left (fun h => by omega)).1
  exfalso
  apply hs
  let u := (m - x) / d
  have hu : u ≤ (m - x) / d := le_rfl
  have hu' := (Nat.le_div_iff_mul_le hd).1 hu
  have hnext : m - x < (u + 1) * d := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self u)
  have htail : u < k - 1 := by
    by_contra! he
    have hz := Nat.mul_le_mul_right d he
    omega
  let v := k - 2 - u
  have hl : k = u + v + 2 := by dsimp [v]; omega
  have hpos := hm 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hpos
  have hfirst := hm (u + 1) (by omega)
  rw [Nat.add_one_mul] at hfirst hnext
  have hend := hm (k - 1) (by omega)
  rw [show k - 1 = (u + 1) + v by omega, Nat.add_mul, Nat.add_one_mul] at hend
  refine ⟨u, v, x, d, hl, hd, by omega, by omega, by omega, by omega⟩

/-- Lower bound for the upstream extremal cardinality for arbitrary sizes of two
intervals whenever their gap excludes mixed progressions. -/
theorem two_interval_bound {k m n g : ℕ} (hk : 2 ≤ k) (hs : ¬ MixedRun k m n g) :
    Set.IsAPOfLengthFree.maxCard k m + Set.IsAPOfLengthFree.maxCard k n ≤
      Set.IsAPOfLengthFree.maxCard k (m + g + n) := by
  classical
  obtain ⟨L, hL, hfL, hcL⟩ := max_attained hk m
  obtain ⟨R, hR, hfR, hcR⟩ := max_attained hk n
  let V := R.image (fun z => m + g + z)
  have hV {x} (hx : x ∈ V) : m + g < x ∧ x ≤ m + g + n := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp (hR hz)
    omega
  have hW {x} (hx : x ∈ L ∪ V) : (0 < x ∧ x ≤ m) ∨ (m + g < x ∧ x ≤ m + g + n) :=
    (Finset.mem_union.mp hx).elim (fun h => Or.inl (Finset.mem_Icc.mp (hL h))) (fun h => Or.inr (hV h))
  have hsub : L ∪ V ⊆ Finset.Icc 1 (m + g + n) := by
    intro x hx
    have hh := hW hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hf : (↑(L ∪ V) : Set ℕ).IsAPOfLengthFree k := by
    apply (free_iff hk).2
    rintro ⟨x, d, hd, hm⟩
    rcases split_two_intervals hk hd hs (fun i hi => hW (hm i hi)) with hleft | hright
    · apply (free_iff hk).1 hfL
      refine ⟨x, d, hd, fun i hi => ?_⟩
      refine (Finset.mem_union.mp (hm i hi)).resolve_right (fun h => ?_)
      have hl := hleft i hi
      have hr := (hV h).1
      omega
    · have h0 := hright 0 (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at h0
      apply (free_iff hk).1 hfR
      refine ⟨x - (m + g), d, hd, fun i hi => ?_⟩
      have hl := hright i hi
      have hv := (Finset.mem_union.mp (hm i hi)).resolve_left (fun h => by
        have hh := (Finset.mem_Icc.mp (hL h)).2
        omega)
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hv
      change m + g + z = x + i * d at he
      rwa [show x - (m + g) + i * d = z by omega]
  have hdis : Disjoint L V := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hl := (Finset.mem_Icc.mp (hL hx)).2
    have hr := (hV hy).1
    omega
  have he : Function.Injective (fun z : ℕ => m + g + z) := fun _ _ => Nat.add_left_cancel
  calc
    _ = (L ∪ V).card := by
      change r k m + r k n = _
      rw [Finset.card_union_of_disjoint hdis, ← hcL, ← hcR]
      simp only [V, Finset.card_image_of_injective _ he]
    _ ≤ _ := card_le_max hsub hf

/-- The shortest ambient interval for this order of entire windows when `k=4`
has length `7*n-1`. The resulting bound is valid for every `k ≥ 4`. -/
theorem seven_mul_sub_one_bound {k n : ℕ} (hk : 4 ≤ k) :
    Set.IsAPOfLengthFree.maxCard k n + Set.IsAPOfLengthFree.maxCard k (4 * n) ≤
      Set.IsAPOfLengthFree.maxCard k (7 * n - 1) := by
  by_cases hz : n = 0
  · subst n
    simpa only [Nat.mul_zero, Nat.zero_sub] using (seven_mul_bound (n := 0) hk)
  have hn : 0 < n := Nat.pos_of_ne_zero hz
  have hd : 0 < 2 * n := by omega
  have h0 : (n - 1) / (2 * n) = 0 := Nat.div_eq_of_lt (by omega)
  have h1 : (4 * n - 1) / (2 * n) < 2 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have hs : ¬ MixedRun k n (4 * n) (2 * n - 1) := by
    rw [mixedRun_iff (by omega) hn (by omega), show 2 * n - 1 + 1 = 2 * n by omega, h0]
    omega
  simpa only [show n + (2 * n - 1) + 4 * n = 7 * n - 1 by omega] using
    two_interval_bound (by omega : 2 ≤ k) hs

/-- Shortening that gap by one allows a crossing four-term progression,
starting at `n` with step `2*n-1`. Sharpness here refers to the placement of
whole windows, independently of which extremizers are chosen. -/
theorem crossing_at_shorter_gap {n : ℕ} (hn : 0 < n) : MixedRun 4 n (4 * n) (2 * n - 2) := by
  refine ⟨0, 2, n, 2 * n - 1, rfl, by omega, hn, ?_, ?_, ?_⟩ <;>
    simp only [Nat.zero_mul, Nat.add_zero, Nat.two_mul] <;> omega

end Erdos142Packing
