module
public import D37NoiseFlow

/-! Bound all nonconstant frequencies of the native head distribution
in squared mean. The clipping at half height is exact. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 7000

def average (q : ℕ) (f : ℕ → ℝ) := (∑ u ∈ indices q, f u)/(indices q).card
def spread (q : ℕ) (f : ℕ → ℝ) := average q fun u => (f u - average q f)^2
def charge (c p : ℝ) := min p (c/2) * (c-min p (c/2))

theorem idx_pos (q : ℕ) : (0:ℝ) < (indices q).card := by
  rw [indices,card_range]; positivity

theorem center_price {x p c : ℝ} (h : x ≤ p) : x*(c-x) ≤ charge c p := by
  rw [charge]
  rcases le_total p (c/2) with hm|hm
  · rw [min_eq_left hm]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (by linarith only [h,hm] : 0 ≤ c-p-x)]
  rw [min_eq_right hm]
  nlinarith only [sq_nonneg (x-c/2)]

theorem spread_eq (q : ℕ) (f : ℕ → ℝ) :
    spread q f = average q (fun u => f u^2) - (average q f)^2 := by
  rw [spread,average]
  conv_lhs =>
    arg 1
    arg 2
    ext u
    rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum]
  unfold average
  have h := idx_pos q
  field_simp
  ring

theorem clipped {f : ℕ → ℝ} {q : ℕ} {p c : ℝ}
    (hf : ∀ u, 0 ≤ f u) (hc : ∀ u, f u ≤ c)
    (hm : ∑ u ∈ indices q, f u ≤ (indices q).card * p) :
    spread q f ≤ charge c p := by
  have h : average q f ≤ p := (div_le_iff₀ (idx_pos q)).mpr (by rw [mul_comm]; exact hm)
  have hs : average q (fun u => f u^2) ≤ c*average q f := by
    rw [average,average,← mul_div_assoc,mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (idx_pos q).le
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hc u) (hf u)
  rw [spread_eq]
  exact le_trans (by linarith only [hs]) (center_price (c:=c) h)

theorem head_price {d : Datum} (hd : validCell d) {q J s : ℕ} (hq : 37 ≤ q)
    (hc : spacing q (d.h+s) J) (hs : s ≤ 2000) (i : ℕ) :
    spread q (head d s i q) ≤ charge (rate q (d.h+s)*J)
      (751*(deposited d s i:ℝ)/(10^9*2^s)) := by
  rw [deposited_eq hd hs]
  exact clipped (head_nonneg d s i q) (height hc (by omega) i)
    ((native_bound d s i hq).trans
      (mul_le_mul_of_nonneg_left (income_bound hd _ _) (idx_pos q).le))

#print axioms spread_eq
#print axioms clipped
#print axioms head_price
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
