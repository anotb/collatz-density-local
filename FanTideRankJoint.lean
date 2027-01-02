module
public import FanTideRankPower
public import FanTideRankPlus
public import FanTideRankMinus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All-horizon mark and prior estimates for the Tide mask. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
set_option exponentiation.threshold 150000
set_option maxHeartbeats 2000000

private theorem log_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_nonneg (by norm_num))

theorem rank_base_log : 0.04001 ≤ lg (329/320) := by
  have h : (2:ℝ)^103 ≤ (329/320:ℝ)^2574 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast (show 2^103 * 320^2574 ≤ 329^2574 from by decide +kernel)
  have hx := log_mono (by positivity) h
  rw [lg_pow,lg_pow,lg_two] at hx
  norm_num only [Nat.cast_ofNat] at hx
  linarith only [hx]

theorem rank_rate_log : lg (1009290063/1000000000) ≤ 0.04 * 0.33356 := by
  have h : (1009290063/1000000000:ℝ)^1499 ≤ 2^20 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast (show 1009290063^1499 ≤ 2^20 * 1000000000^1499 from by decide +kernel)
  have hx := log_mono (by positivity) h
  rw [lg_pow,lg_pow,lg_two] at hx
  norm_num only [Nat.cast_ofNat] at hx
  linarith only [hx]

theorem mask_rank_exact (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun w => (329/320:ℝ)^rank w) ≤
      (1009290063/1000000000:ℝ)^t * (1159748718/1000000000) := by
  simpa only [Nat.cast_ofNat] using
    RankCert.tilt_bound (a:=329) (b:=320) (R:=1009290063)
      (by decide) RankCert.fitPower x t hx

theorem mask_rank_right (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun w => (251/250:ℝ)^rank w) ≤
      (1001313892/1000000000:ℝ)^t * (1020143057/1000000000) := by
  simpa only [Nat.cast_ofNat] using
    RankCert.tilt_bound (a:=251) (b:=250) (R:=1001313892)
      (by decide) RankCert.fitPlus x t hx

theorem mask_rank_left (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun w => ((251/250:ℝ)⁻¹)^rank w) ≤
      (998737035/1000000000:ℝ)^t * (1016365338/1000000000) := by
  rw [inv_div]
  simpa only [Nat.cast_ofNat] using
    RankCert.tilt_bound (a:=250) (b:=251) (R:=998737035)
      (by decide) RankCert.fitMinus x t hx

#print axioms mask_rank_exact
#print axioms mask_rank_right
#print axioms mask_rank_left
#print axioms rank_base_log
#print axioms rank_rate_log
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
