import Erdos142DyadicCovers

open Erdos142Packing

#print axioms Erdos142Packing.interval_family_confinement
#print axioms Erdos142Packing.geometric_confinement
#print axioms Erdos142Packing.prepend_multiples
#print axioms Erdos142Packing.crossing_of_multiples
#print axioms Erdos142Packing.noCrossing_radix_add_one_iff
#print axioms Erdos142Packing.noCrossing_radix_add_two_iff
#print axioms Erdos142Packing.crossing_of_adjacent_room
#print axioms Erdos142Packing.noCrossing_balanced_iff
#print axioms Erdos142Packing.noCrossing_dyadic_five_iff
#print axioms Erdos142Packing.dyadic_packing_bound
#print axioms Erdos142Packing.stride_class_free
#print axioms Erdos142Packing.dyadic_cover_gluing
#print axioms Erdos142Packing.dyadic_triple_on_distinct_scales
#print axioms Erdos142Packing.card_le_mul_maxCard_of_cover
#print axioms Erdos142Packing.dyadic_local_cover_bound
#print axioms Erdos142Packing.dyadic_shell_cover
#print axioms Erdos142Packing.dyadic_shell_cover_cost

-- Right endpoints are included. The sharp dyadic transition survives all
-- dilations, and a single extra integer in the endpoint reverses the answer.
example (n : ℕ) (hn : 0 < n) : NoCrossing 4 2 (3*n) (4*n) :=
  (noCrossing_radix_add_two_iff (by decide : 2 ≤ 2) (by omega : 3*n < 4*n)).2 (by omega)

example (n : ℕ) (hn : 0 < n) : ¬ NoCrossing 4 2 (3*n) (4*n + 1) := by
  rw [noCrossing_radix_add_two_iff (by decide : 2 ≤ 2) (by omega)]
  omega

example : NoCrossing 5 2 3 4 := (noCrossing_dyadic_five_iff (by decide)).2 (by decide)

example : ¬ NoCrossing 3 2 3 4 := by
  rw [noCrossing_radix_add_one_iff (by decide : 2 ≤ 2) (by decide)]
  decide

example : NoCrossing 4 3 2 3 := (noCrossing_radix_add_one_iff (by decide) (by decide)).2 (by decide)
example : NoCrossing 5 3 5 9 := (noCrossing_radix_add_two_iff (by decide) (by decide)).2 (by decide)
example : NoCrossing 12 4 2 6 :=
  (noCrossing_balanced_iff (q := 4) (t := 2) (by decide) (by decide)).2 (by decide)

-- A mixed triple with arbitrarily distant first and second scales.
example (L : ℕ) : ∃ J d : ℕ, L < J ∧ 0 < d ∧ InBlock 3 4 2 0 4 ∧
    InBlock 3 4 2 J (4 + d) ∧ InBlock 3 4 2 (J + 1) (4 + 2*d) :=
  dyadic_triple_on_distinct_scales (by decide) L
