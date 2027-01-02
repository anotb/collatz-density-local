/- Copyright 2026 Rahil Banthia. Released under Apache-2.0. -/
module
public import DensityTwin

public section
namespace CollatzInterval
set_option exponentiation.threshold 700000

/-- The lower bounds use N as the denominator of the proportion.
The unrounded inequality holds from N = 4 onward. Natural division
gives the stated floors at every N. -/
theorem fast_count (N : ℕ) :
    (4 ≤ N → N ≤ 2^25715 * D N) ∧
    N / 2^25715 ≤ D N ∧ N / 2^65536 ≤ D N :=
  ⟨density_twin N, all_cutoffs_twin N, k4_twin N⟩

/-- The cutoff 4 is sharp for the unrounded bound, since the
open interval (1, 3) contains no odd integer. -/
theorem sharp_cutoff : D 3 = 0 :=
  empty_three

#print axioms fast_count
#print axioms sharp_cutoff
end CollatzInterval
end
