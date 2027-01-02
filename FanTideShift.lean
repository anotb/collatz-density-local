module
public import FanTideShiftData
public import FanTideShiftMean
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Joint price from a specified five-trit source, at every horizon. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 150000

namespace Scale

private theorem ceil_mul {w : ℕ} (hw : 0<w) (a : ℕ) : a ≤ w * up a w := by
  have he := Nat.mod_add_div (a+w-1) w
  have hm := Nat.mod_lt (a+w-1) hw
  unfold up
  omega

private theorem factor_mod (x : ℕ) (hx : x%3≠0) :
    factor ((2*(x%729)-1)/3) = factor (move x true) := by
  have hm := mask_move_mod729 x true hx
  change factor (move (x%729) true) = _
  unfold factor broad
  rw [hm]

private theorem unpack (x : ℕ) (hx : x%3 ≠ 0) :
    5900*300000000*300000000*maskB x +
    8409*300000000*maskA x*P (2*x) +
    factor (move x true)*300000000*maskB x*P (move x true) ≤
    (10000 * maskWN x)*(300000000*P x) := by
  have hu : 0 < 10000 * maskWN x := Nat.mul_pos (by decide)
    (lt_of_lt_of_le (by decide) (maskWN_lower x hx))
  have h3 : (x%729)%243=x%243 := Nat.mod_mod_of_dvd _ (by decide)
  have hA : maskA (x%729) = maskA x := by rw [← maskA_mod (x%729),h3,maskA_mod]
  have hB : maskB (x%729) = maskB x := by rw [← maskB_mod (x%729),h3,maskB_mod]
  have hW : maskWN (x%729) = maskWN x := by rw [← maskWN_mod (x%729),h3,maskWN_mod]
  have hr := (Plane.certified checked x hx).2.2
  simp only [table,hW,hA,hB,zero_add,factor_mod x hx] at hr
  have h := Nat.mul_le_mul_left (10000 * maskWN x) hr
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc _ _ (Plane.value .d12 proposed (2*x)),
    ← Nat.mul_assoc _ _ (Plane.value .d12 proposed ((2*x-1)/3))] at h
  exact le_trans (Nat.add_le_add
    (Nat.add_le_add (ceil_mul hu _) (Nat.mul_le_mul_right _ (ceil_mul hu _)))
    (Nat.mul_le_mul_right _ (ceil_mul hu _))) h

def V (x : ℕ) : ℝ := P x / 300000000

private theorem real_row {a k w p s z f : ℕ}
    (h : 5900*300000000*300000000*k + 8409*300000000*a*s + f*300000000*k*z ≤
      (10000*w)*(300000000*p)) :
    (a:ℝ)*(0.84090*((s:ℝ)/300000000)) +
      (k:ℝ)*(0.590+((f:ℝ)/10000)*((z:ℝ)/300000000)) ≤ (p:ℝ)/300000000*w := by
  have h' : 5900*300000000*300000000*(k:ℝ)+8409*300000000*a*s +
      (f:ℝ)*300000000*k*z ≤ (10000*(w:ℝ))*(300000000*p) := by exact_mod_cast h
  linarith only [h']

theorem valid : Rows maskLaw V broad := by
  intro x hx
  rw [maskLaw_expect_le x hx,maskA_mod,maskB_mod]
  have hs (y : ℕ) : slope (broad y) = (factor y:ℝ)/10000 := by
    unfold factor slope
    cases broad y <;> norm_num
  rw [hs]
  exact real_row (unpack x hx)

theorem bounded (x : ℕ) (_hx : x%3 ≠ 0) : 0 ≤ V x ∧ V x ≤ limit (broad x) := by
  have hm := (peak_at x).1.trans (peak_at x).2
  have hc : (P x:ℝ) ≤ ((if broad x then 1725000000 else 1200000000 : ℕ):ℝ) :=
    by exact_mod_cast hm
  unfold V limit
  constructor
  · positivity
  · apply (div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 300000000)).trans
    cases broad x <;> norm_num

end Scale

theorem mask_shift146_exact (x t : ℕ) (hr : x%243=146) :
    mean maskLaw x t (fun w => lg (1+(num w:ℝ)/2^t)) ≤ 540871331/300000000 := by
  have hx : x%3 ≠ 0 := by omega
  apply (Scale.at_one maskFair Scale.bounded Scale.valid x t hx).trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast Scale.peak146 x hr) (by norm_num)

theorem mask_shift146 (x t : ℕ) (hr : x%243=146) :
    mean maskLaw x t (fun w => lg (1+(num w:ℝ)/2^t)) ≤ 1.803 :=
  (mask_shift146_exact x t hr).trans (by norm_num)

theorem mask_W146 (x : ℕ) (hr : x%243=146) : maskW x = 1209631512 := by
  rw [←maskW_mod x,hr,maskW]
  exact_mod_cast (by decide +kernel : maskWN 146=1209631512)

theorem mask_weight146 (x y : ℕ) (hr : x%243=146) :
    lg (maskW y/maskW x) ≤ 0.673 := by
  have hx := mask_W146 x hr
  by_cases hy : y%3=0
  · norm_num [maskW,maskWN_zero y hy,lg]
  have hv : (0:ℝ)<maskW y/maskW x := div_pos (maskW_pos y hy) (by rw [hx];norm_num)
  have hh : maskW y/maskW x ≤ 1927426639/1209631512 := by
    rw [hx]
    exact div_le_div_of_nonneg_right (maskW_upper _) (by norm_num)
  have hl : (1927426639/1209631512:ℝ)^1000 ≤ 2^673 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast (by decide +kernel :
      (1927426639:ℕ)^1000 ≤ 2^673*1209631512^1000)
  have hp := (pow_le_pow_left₀ hv.le hh 1000).trans hl
  have hg : lg ((maskW y/maskW x)^1000) ≤ lg (2^673) :=
    div_le_div_of_nonneg_right (Real.log_le_log (pow_pos hv _) hp)
      (Real.log_nonneg (by norm_num))
  rw [lg_pow,lg_pow,lg_two] at hg
  norm_num only [Nat.cast_ofNat] at hg
  linarith only [hg]

#print axioms Scale.valid
#print axioms Scale.bounded
#print axioms mask_shift146_exact
#print axioms mask_shift146
#print axioms mask_W146
#print axioms mask_weight146
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
