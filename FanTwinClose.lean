module
public import FanTwinWin
public import FanTwinBudget1
public import FanTwinBudget2
public import FanTideRankCuts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two full price comparisons, with an input on the mean terminal weight. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 5400000


namespace Tide
namespace Twin
open Forecast

set_option exponentiation.threshold 600000

theorem win8269 [Pack.HighBounds] (hv : Valid) {B : Finset ℕ}
    (hw : ∀ x : ℕ, x%243=146 → mean maskLaw x 13107 (fun w => lg (maskW (walk x w)/maskW x)) ≤ 0.19)
    (hd : density 3762 B ≤ 1/2^74) (A : Finset ℕ)
    (hA : A.Nonempty) (hx : ∀ x ∈ A, x%243=146)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code 8269 13107 x = code 8269 13107 y → x=y)
    (hh : 1/2^338 < 162*density 8269 A) :
    ∃ x ∈ A, 1/2^1573 < gain x 13107 3762 4650 B := by
  refine win 3762 8269 13107 4650 1573 338 74 347 9.1 (258/10000) _ _ hw
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) ?_ Tide.prior13107 (by decide +kernel)
    (by norm_num) (by norm_num) (budget2 hv) (by norm_num) hd A hA hx inj hh
  · simpa only [Nat.cast_ofNat,Tide.topRank,Nat.reduceSub,Nat.reduceAdd] using Tide.prob_of_nat 13178 4584 258 (by decide +kernel)
  · simpa only [Nat.cast_ofNat,Tide.topRank,Nat.reduceSub,Nat.reduceAdd] using Tide.prob_of_nat 13178 4728 5 (by decide +kernel)

theorem win17755 [Pack.HighBounds] (hv : Valid) {B : Finset ℕ}
    (hw : ∀ x : ℕ, x%243=146 → mean maskLaw x 28142 (fun w => lg (maskW (walk x w)/maskW x)) ≤ 0.19)
    (hd : density 8271 B ≤ 1/2^338) (A : Finset ℕ)
    (hA : A.Nonempty) (hx : ∀ x ∈ A, x%243=146)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code 17755 28142 x = code 17755 28142 y → x=y)
    (hh : 1/2^2163 < 162*density 17755 A) :
    ∃ x ∈ A, 1/2^3215 < gain x 28142 8271 9663 B := by
  refine win 8271 17755 28142 9663 3215 2163 338 2172 9.85 (692/10000) _ _ hw
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (by decide) ?_ Tide.prior28142 (by decide +kernel)
    (by norm_num) (by norm_num) (budget1 hv) (by norm_num) hd A hA hx inj hh
  · simpa only [Nat.cast_ofNat,Tide.topRank,Nat.reduceSub,Nat.reduceAdd] using Tide.prob_of_nat 28213 9561 692 (by decide +kernel)
  · simpa only [Nat.cast_ofNat,Tide.topRank,Nat.reduceSub,Nat.reduceAdd] using Tide.prob_of_nat 28213 9741 5 (by decide +kernel)

end Twin

end Tide
#print axioms Tide.Twin.win8269
#print axioms Tide.Twin.win17755
end CollatzLocal.TritCube.Path.Fan
end
end
