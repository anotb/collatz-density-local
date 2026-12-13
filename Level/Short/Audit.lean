module

import Level.Short.Main

/-!
# Check the updated count against the two original maps
-/

open Finset

#print collatz
#print collatzAccel
#print ReachWithin
#check CollatzLocal.Gate.Fine.unrounded
#check CollatzLocal.Gate.Fine.density

#print axioms CollatzLocal.Gate.Smooth.step
#print axioms CollatzLocal.Gate.Smooth.test_mean
#print axioms CollatzLocal.Gate.Smooth.square_mean
#print axioms CollatzLocal.Gate.Smooth.price
#print axioms CollatzLocal.Gate.Smooth.pair_linear
#print axioms CollatzLocal.Gate.Smooth.single_linear
#print axioms CollatzLocal.Gate.Smooth.pair_square
#print axioms CollatzLocal.Gate.Smooth.point
#print axioms CollatzLocal.Gate.Smooth.increment
#print axioms CollatzLocal.Gate.Smooth.short_mean
#print axioms CollatzLocal.Gate.Fine.prefix_exists
#print axioms CollatzLocal.Gate.Fine.Prefix.columns
#print axioms CollatzLocal.Gate.Fine.signed_subset
#print axioms CollatzLocal.Gate.Fine.fine_increment
#print axioms CollatzLocal.Gate.Fine.fine_value
#print axioms CollatzLocal.Gate.Fine.times
#print axioms CollatzLocal.Sprout.square
#print axioms CollatzLocal.Gate.Fine.kept_lower
#print axioms CollatzLocal.Gate.Fine.visits_lower
#print axioms CollatzLocal.Gate.Fine.bounds_of_visit
#print axioms CollatzLocal.Gate.Fine.narrow_words
#print axioms CollatzLocal.Gate.Fine.budget
#print axioms CollatzLocal.Gate.Fine.count
#print axioms CollatzLocal.Family.unique_vertex
#print axioms CollatzLocal.Family.sum_columns
#print axioms CollatzLocal.Family.save
#print axioms CollatzLocal.Gate.Fine.count_column
#print axioms CollatzLocal.Gate.Fine.family_bound
#print axioms CollatzLocal.Gate.Fine.count_large
#print axioms FourRoute.Ten.Credit.intersect_gain
#print axioms FourRoute.Ten.Credit.save_gain
#print axioms FourRoute.Wide.verified
#print axioms FourRoute.Wide.realizes
#print axioms FourRoute.Wide.price_growth_le
#print axioms FourRoute.Wide.PriceCheck.valid
#print axioms FourRoute.Wide.PriceCheck.drop
#print axioms FourRoute.Wide.good_once
#print axioms FourRoute.Wide.price_bad_step
#print axioms FourRoute.Wide.Warm.descent
#print axioms FourRoute.Wide.Warm.ascent
#print axioms FourRoute.Wide.warm
#print axioms FourRoute.Wide.mostly
#print axioms FourRoute.Wide.from_one
#print axioms CollatzLocal.Gate.Fine.seed_of_precision
#print axioms CollatzLocal.Gate.Fine.unrounded
#print axioms CollatzLocal.Gate.Fine.density

example (N : ℕ) :
    ⌊(1 / ((2 : ℚ) ^ (862127422 : ℕ))) * N⌋₊ ≤
    #{n ∈ range N | N < 3 * n ∧ Odd n ∧
      (∃ t ≤ ⌊(10.42818 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => if x % 2 = 0 then x / 2 else 3 * x + 1)^[t] n = 1) ∧
      ∃ j ≤ ⌊(3.47606 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1))^[j] n = 1} :=
  CollatzLocal.Gate.Fine.unrounded N

example (N : ℕ) :
    ⌊(1 / ((2 : ℚ) ^ (1073741824 : ℕ))) * N⌋₊ ≤
    #{n ∈ range N | N < 3 * n ∧ Odd n ∧
      (∃ t ≤ ⌊(10.42818 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => if x % 2 = 0 then x / 2 else 3 * x + 1)^[t] n = 1) ∧
      ∃ j ≤ ⌊(3.47606 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1))^[j] n = 1} :=
  CollatzLocal.Gate.Fine.density N
