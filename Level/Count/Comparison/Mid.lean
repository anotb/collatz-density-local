module

public import Level.Count.Comparison.MidBound
public import Level.Count.Comparison.ActivePair

/-! # Intermediate visits from the marked lower bound and the active offset strip -/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {α : BWord → ℝ} {N t : ℕ}

theorem mid_visit_early (ht : 1 ≤ t) (hL : 322071 ≤ clockLevel N t)
    (hU : clockLevel N t < 149999998) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (hm : Mid.Terminal A α t) : VisitPack N t :=
  mid_visit_of_strip ht hL hU hA hα hm fun _ hj _ hu => family_offset hA hj hu

theorem mid_visit (ht : 1 ≤ t) (hL : 399920 ≤ clockLevel N t)
    (hU : clockLevel N t < 149999998) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (hm : Mid.Terminal A α t) : VisitPack N t :=
  mid_visit_early ht (le_trans (by norm_num) hL) hU hA hα hm

end CollatzLocal.Narrow
end
