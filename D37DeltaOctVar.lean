module
public import D37DeltaOctVarScalar
public import D37DeltaOctList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tilted second moment of eight labels. A linear bound in the absolute
values handles moderate tilts. Beyond them, four near-endpoint labels pay
for the four remaining labels. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
open Real Finset Gauss
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace Tilt

theorem nonnegative {l h a : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h) (hh' : h ≤ 0.06)
    (ha : a ≤ 1) (t : ℕ → ℝ) (ht : ∀ i < 8, |t i| ≤ a)
    (hc : (∑ i ∈ range 8, |t i|) ≤ 5)
    (hn : 4 ≤ ((range 8).filter (fun i => a - t i ≤ 1)).card) :
    ∃ m : ℝ, (∑ i ∈ range 8, ((t i - m)^2 - 0.64) * w l h (t i)) ≤ 0 := by
  rcases le_total l 1 with hu | hu
  · refine ⟨c l,le_trans (sum_le_sum (s := range 8)
      (fun i hi => small_scalar hl hu hh hh' ((ht i (mem_range.mp hi)).trans ha))) ?_⟩
    rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
    linarith only [hc]
  let p := fun i => a - t i ≤ 1
  classical
  let v := w l h (a-1)
  have hv : 0 ≤ v := (exp_pos _).le
  have hb (i : ℕ) (hi : i ∈ range 8) :
      ((t i - (a-0.62))^2 - 0.64) * w l h (t i) ≤
        0.48*v - (if p i then 0.96*v else 0) := by
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp (ht i (mem_range.mp hi))
    by_cases hpi : p i
    · rw [ite_eq_left hpi]
      refine (near hu hh hh' ha ht₂ hpi).trans_eq ?_
      unfold v
      ring
    rw [ite_eq_right hpi,sub_zero]
    exact far hu hh ha (le_of_not_ge hpi) (by linarith only [ha,ht₁])
  refine ⟨a-0.62,le_trans (sum_le_sum hb) ?_⟩
  rw [sum_sub_distrib,← sum_filter,sum_const,card_range,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,Nat.cast_ofNat]
  have hcard : (4:ℝ) ≤ (((range 8).filter p).card : ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right hcard hv]

theorem any_sign {l h a : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 0.06)
    (ha₀ : 0 ≤ a) (ha : a ≤ 1) (t : ℕ → ℝ) (ht : ∀ i < 8, |t i| ≤ a)
    (hmin : ∃ i < 8, t i = -a) (hmax : ∃ i < 8, t i = a)
    (hd : ∀ i < 8, ∀ j < 8, t i-t j ≤ (small (delta i j) : ℝ)) :
    ∃ m : ℝ, (∑ i ∈ range 8, ((t i - m)^2 - 0.64) * w l h (t i)) ≤ 0 := by
  have hc := shape ha₀ ha t ht hmin hmax hd
  rcases le_total 0 l with hl | hl
  · exact nonnegative hl hh hh' ha t ht hc (nearHigh ha₀ ha t ht hmin hmax hd)
  have hn := nearLow ha₀ ha t ht hmin hmax hd
  obtain ⟨m,hm⟩ := nonnegative (neg_nonneg.mpr hl) hh hh' ha (fun i => -t i)
    (fun i hi => by simpa only [abs_neg] using ht i hi)
    (by simpa only [abs_neg] using hc) (by simpa only [sub_neg_eq_add] using hn)
  refine ⟨-m,le_trans (le_of_eq ?_) hm⟩
  apply sum_congr rfl
  intro i _
  simp only [w,neg_mul_neg,neg_sq]
  ring

end Tilt

private theorem center_variance {a s x : ℝ} (z : ℕ → ℝ) (m : ℝ)
    (hv : s^2 ≤ 1 - 0.64*a^2)
    (hc : (∑ i ∈ range 8, ((z i - m)^2 - 0.64*a^2) * pdf (x + z i)) ≤ 0) :
    second (range 8) z x * mass (range 8) z x - first (range 8) z x ^ 2 ≤
      (1 - s ^ 2) * mass (range 8) z x ^ 2 := by
  have hp : (range 8).Nonempty := ⟨0,mem_range.mpr (by decide)⟩
  have hc' : second (range 8) z x - 2*m*first (range 8) z x +
      (m^2 - 0.64*a^2)*mass (range 8) z x ≤ 0 := by
    refine le_trans (le_of_eq ?_) hc
    unfold second first mass
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hs : 0.64*a^2 ≤ 1-s^2 := by linarith only [hv]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hc' (mass_pos hp z x).le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg (mass (range 8) z x)),
    sq_nonneg (first (range 8) z x - m * mass (range 8) z x)]

theorem variance64 : Var 0.64 := by
  intro a s ha ha' _ hv z hd x
  have hs : (range 8).Nonempty := ⟨0,mem_range.mpr (by decide)⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range 8) z hs
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range 8) z hs
  let b := (z j+z i)/2
  let r := (z j-b)/a
  let t := fun k => (z k-b)/a
  have hz (k : ℕ) : a*t k = z k-b := mul_div_cancel₀ _ ha.ne'
  have hr : 0 ≤ r := (le_div_iff₀ ha).mpr (by unfold b; linarith only [hmin j hj])
  have hr' : r ≤ 1 := by
    have h₂ : (small (delta j i) : ℝ) ≤ 2 := by
      exact_mod_cast (show small (delta j i) ≤ 2 by unfold small; split_ifs <;> decide)
    have h₃ := (hd j (mem_range.mp hj) i (mem_range.mp hi)).trans
      (mul_le_mul_of_nonneg_right h₂ ha.le)
    apply (div_le_iff₀ ha).mpr
    unfold b
    linarith only [h₃]
  have ht : ∀ k < 8, |t k| ≤ r := by
    intro k hk
    have hu := hmin k (mem_range.mpr hk)
    have hw := hmax k (mem_range.mpr hk)
    rw [abs_le]
    unfold t r
    rw [← neg_div]
    constructor <;> apply div_le_div_of_nonneg_right _ ha.le <;> unfold b <;> linarith only [hu,hw]
  have hlo : ∃ k < 8, t k = -r := by
    refine ⟨i,mem_range.mp hi,?_⟩
    unfold t r b
    ring
  have hhi : ∃ k < 8, t k = r := ⟨j,mem_range.mp hj,rfl⟩
  have hdiff : ∀ p < 8, ∀ q < 8, t p-t q ≤ (small (delta p q) : ℝ) := by
    intro p hp q hq
    apply (mul_le_mul_iff_of_pos_left ha).mp
    linarith only [hz p,hz q,hd p hp q hq]
  obtain ⟨m,hm⟩ := Tilt.any_sign (l:=-a*(x+b)) (h:=a^2/2)
    (by positivity) (by linarith only [ha']) hr hr' t ht hlo hhi hdiff
  apply center_variance z (b+a*m) hv
  refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg a) (pdf_pos (x+b)).le) hm)
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  have hn : z k = b+a*t k := by linarith only [hz k]
  rw [hn,← add_assoc x b, pdf_shift]
  have he : -(a*t k)*(x+b)-(a*t k)^2/2 =
      -a*(x+b)*t k - a^2/2*(t k)^2 := by ring
  rw [he]
  unfold Tilt.w
  ring

#print axioms variance64
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
end
end
