import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2

/-! Specialization of the geometric block criterion to the registered packing step. -/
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

private theorem label_order {a b q i j x y : Nat} (hq : 0 < q) (hs : b ≤ a * q)
    (hx : InBlock a b q i x) (hy : InBlock a b q j y) (hxy : x ≤ y) : i ≤ j := by
  apply Nat.le_of_not_gt
  intro hji
  have h := separated_endpoints (w := 1) hq (by simpa using hs) hji
  simp only [Nat.one_mul] at h
  exact (Nat.not_lt_of_ge (Nat.le_trans hxy (Nat.le_trans hy.2 h))) hx.1

private theorem same_label_of_le_double {a b q i j x y : Nat}
    (hq : 0 < q) (hsep : 2 * b ≤ a * q) (hx : InBlock a b q i x)
    (hy : InBlock a b q j y) (hxy : x ≤ y) (hdouble : y ≤ 2 * x) : i = j := by
  have hij := label_order hq (by omega : b ≤ a * q) hx hy hxy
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
  have horder := label_order (by omega) hs hfirst hsecond (by omega)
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

end Erdos142Packing

open Erdos142Packing

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2.H2 := by
  intro k hk B hb hf
  rintro ⟨x, d, hd, hm⟩
  choose! label point hp he using hm
  have hthree : NoCrossing 3 4 4 5 :=
    (noCrossing_iff (by decide) (by decide) (by decide) (by decide)).2 (by decide)
  have hm' (i : ℕ) (hi : i < k) : InBlock 4 5 4 (label i) (x + i * d) := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hb _ (hp i hi))
    have hx := he i hi
    constructor <;> omega
  have hc := hthree.of_le_length (by decide) hk x d label hd hm'
  apply hf (label 0)
  refine ⟨point 0, d, hd, fun i hi => ?_⟩
  have hx := he 0 (by omega)
  have hy := he i hi
  have hp' := hp i hi
  rw [hc i hi] at hy hp'
  have hv : point 0 + i * d = point i := by simp only [Nat.zero_mul, Nat.add_zero] at hx; omega
  exact hv ▸ hp'
