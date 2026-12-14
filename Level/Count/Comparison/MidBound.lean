module

public import Level.Count.Comparison.MidStage
public import Level.Count.Comparison.MidLast

/-!
# The intermediate visit estimate

At the chosen horizon K, charge the terminal clock window and every
earlier booking to a first-passage family within one generation.
If there are too few visits then each of these at most 253 families
costs at most 0.00001 in scaled mass.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {α : BWord → ℝ} {N t : ℕ}

theorem mid_visit_of_strip (ht : 1 ≤ t) (hL : 399920 ≤ clockLevel N t)
    (hU : clockLevel N t < 149999998) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (hm : Mid.Terminal A α t)
    (hs : ∀ j ≤ 256, ∀ u ∈ family A j, 59 / 64 ≤ (boff u : ℝ) ∧
      (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 78) : VisitPack N t := by
  by_contra bad
  have hN : 0 < N := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at hL
    norm_num [clockLevel, Real.logb] at hL
  have a : Mid.Input A N t := ⟨hA,hN,ht,hL,bad,hs⟩
  obtain ⟨j,K,hl,hj,hd,he,hk,hk'⟩ := Mid.date_exists hL hU
  have hx := hm _ (Mid.stop_weighted hA hα N t) (Mid.stop_decreasing hA hα N t)
    (Mid.stop_seed hA hL α) j K hl hj hd he
  have hb := hx.trans (add_le_add (a.book_bound hα hj hd hk') (a.last_bound hα hj hd he hk hk'))
  norm_num at hb

end CollatzLocal.Narrow
end
