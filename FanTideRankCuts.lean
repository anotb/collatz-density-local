module
public import FanTideRankWindow
import Mathlib.Tactic.NormNum

/-! One rank prior at each of the two deployment clocks, uniform in the starting unit. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide

set_option maxHeartbeats 12000000
set_option exponentiation.threshold 150000
set_option Elab.async false

theorem tight13107 (x : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x 13107 (fun w => -lg (flatRank 4246 185 (rank w))) ≤
      (9030:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using
    mask_rank_window x 13107 4246 185 419431 8789 9030 hx (by decide +kernel)

theorem tight28142 (x : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x 28142 (fun w => -lg (flatRank 9117 347 (rank w))) ≤
      (9722:ℝ)/1000 := by
  simpa only [Nat.cast_ofNat] using
    mask_rank_window x 28142 9117 347 242740 9582 9722 hx (by decide +kernel)

theorem prior13107 :
    ∃ G : ℕ → ℝ, Prior G ∧ ∀ x : ℕ, x%3 ≠ 0 →
      mean maskLaw x 13107 (fun w => -lg (G (rank w))) ≤ 9.1 :=
  ⟨flatRank 4246 185, flatRank_valid _ _, fun x hx =>
    (tight13107 x hx).trans (by norm_num)⟩

theorem prior28142 :
    ∃ G : ℕ → ℝ, Prior G ∧ ∀ x : ℕ, x%3 ≠ 0 →
      mean maskLaw x 28142 (fun w => -lg (G (rank w))) ≤ 9.85 :=
  ⟨flatRank 9117 347, flatRank_valid _ _, fun x hx =>
    (tight28142 x hx).trans (by norm_num)⟩

#print axioms prior13107
#print axioms prior28142
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
