module
public import FanTideRankJoint
public import FanTideRankMirror
public import FanTideRankFlat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert two rank bounds into an expected code length for a prescribed clock. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 150000

theorem mask_rank_mirror (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun w => ((329/320:ℝ)⁻¹)^rank w) ≤
      (991315723/1000000000:ℝ)^t * (1115676105/1000000000) := by
  rw [inv_div]
  simpa only [Nat.cast_ofNat] using
    RankCert.tilt_bound (a:=320) (b:=329) (R:=991315723)
      (by decide) RankCert.fitMirror x t hx

/-- The two exponents are cleared over a common denominator. The remaining
tests measure the normalizing cost and total payment in thousandths of a bit. -/
def RankTest (t k L c h d : ℕ) : Prop :=
    (1009290063^t * 1159748718 * 320^k * 320^k +
        991315723^t * 1115676105 * 329^k * 329^k) * 320^L * 1000000 ≤
      c * 329^L * 1000000000^t * 1000000000 * 329^k * 320^k ∧
    (18*L+649)^1000 ≤ 2^h * 9^1000 ∧
    h * 1000000 + 574 * c ≤ d * 1000000

instance (t k L c h d : ℕ) : Decidable (RankTest t k L c h d) := by
  unfold RankTest
  infer_instance

private theorem algebra (P N V A B C D Z : ℝ)
    (hv : 0 < V) (ha : 0 < A) (hb : 0 < B) (hd : 0 < D)
    (h : (P*1159748718*B*B + N*1115676105*A*A)*D*1000000 ≤
      Z*C*V*1000000000*A*B) :
    P/V * (1159748718/1000000000)/(A/B) +
      N/V * (1115676105/1000000000)/(B/A) ≤ Z/1000000*(C/D) := by
  field_simp
  linarith only [h]

private theorem lg_cap {x : ℝ} {h : ℕ} (hx : 0 < x) (he : x^1000 ≤ 2^h) :
    lg x ≤ (h:ℝ)/1000 := by
  have hm : lg (x^1000) ≤ lg (2^h) := div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) he) (Real.log_nonneg (by norm_num))
  rw [lg_pow,lg_pow,lg_two] at hm
  norm_num only [Nat.cast_ofNat] at hm
  linarith only [hm]

theorem mask_rank_window (x t k L c h d : ℕ) (hx : x%3 ≠ 0) (test : RankTest t k L c h d) :
    mean maskLaw x t (fun w => -lg (flatRank k L (rank w))) ≤ (d:ℝ)/1000 := by
  obtain ⟨hc,hn,hd⟩ := test
  have h₀ := flatRank_mean maskFair x t k L _ _ ((c:ℝ)/1000000)
    (mask_rank_exact x t hx) (mask_rank_mirror x t hx)
  have bound : mean maskLaw x t (fun w => -lg (flatRank k L (rank w))) ≤
      lg (2*L+649/9)+14*lg (329/320)*((c:ℝ)/1000000) := by
    apply h₀
    rw [inv_div]
    simp only [div_pow]
    refine algebra _ _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity) ?_
    exact_mod_cast hc
  have a : lg (2*L+649/9) ≤ (h:ℝ)/1000 := by
    refine lg_cap (by positivity) ?_
    rw [show (2:ℝ)*L+649/9 = (18*L+649)/9 by ring, div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast hn
  have b : lg (329/320) ≤ ((41:ℕ):ℝ)/1000 := by
    refine lg_cap (by positivity) ?_
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast (show 329^1000 ≤ 2^41 * 320^1000 from by decide +kernel)
  have cost : (h:ℝ)*1000000+574*c ≤ (d:ℝ)*1000000 := by exact_mod_cast hd
  have bz := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg c)
  norm_num only [Nat.cast_ofNat] at bz
  linarith only [bound,a,bz,cost]

#print axioms mask_rank_mirror
#print axioms mask_rank_window
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
