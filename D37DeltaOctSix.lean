module
public import D37DeltaOctSixSmall
public import D37DeltaOctSixHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A tilted variance bound of 3/5 for all eight-label configurations. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
open Real Finset Gauss
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace Six
open Tilt

theorem oriented {l h a : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h) (hh' : h ≤ 0.06)
    (ha : a ≤ 1) (t : ℕ → ℝ) (ht : ∀ i < 8, |t i| ≤ a)
    (hc : (∑ i ∈ range 8, |t i|) ≤ 5)
    (hn : 4 ≤ ((range 8).filter (fun i => a - t i ≤ 1)).card) (tags : Counts t) :
    ∃ m : ℝ, (∑ i ∈ range 8, ((t i - m)^2 - 0.60) * w l h (t i)) ≤ 0 := by
  rcases le_total l 1 with hu | hu
  · exact moderate hl hu hh hh' t (fun i hi => (ht i hi).trans ha) hc tags
  exact high60 hu hh hh' ha t ht hn

theorem anySign {l h a : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 0.06)
    (ha₀ : 0 ≤ a) (ha : a ≤ 1) (t : ℕ → ℝ) (ht : ∀ i < 8, |t i| ≤ a)
    (hmin : ∃ i < 8, t i = -a) (hmax : ∃ i < 8, t i = a)
    (hd : ∀ i < 8, ∀ j < 8, t i-t j ≤ (small (delta i j) : ℝ)) :
    ∃ m : ℝ, (∑ i ∈ range 8, ((t i - m)^2 - 0.60) * w l h (t i)) ≤ 0 := by
  by_cases hsmall : a ≤ 1/2
  · refine ⟨0,sum_nonpos ?_⟩
    intro i hi
    have hs := pow_le_pow_left₀ (abs_nonneg _) ((ht i (mem_range.mp hi)).trans hsmall) 2
    rw [sq_abs] at hs
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs]) (exp_pos _).le
  have tags := counts (lt_of_not_ge hsmall) t hmin hmax hd
  have hc := shape ha₀ ha t ht hmin hmax hd
  rcases le_total 0 l with hl | hl
  · exact oriented hl hh hh' ha t ht hc (nearHigh ha₀ ha t ht hmin hmax hd) tags
  have hn := nearLow ha₀ ha t ht hmin hmax hd
  obtain ⟨m,hm⟩ := oriented (neg_nonneg.mpr hl) hh hh' ha (fun i => -t i)
    (fun i hi => by simpa only [abs_neg] using ht i hi)
    (by simpa only [abs_neg] using hc) (by simpa only [sub_neg_eq_add] using hn) tags.neg
  refine ⟨-m,le_trans (le_of_eq ?_) hm⟩
  apply sum_congr rfl
  intro i _
  simp only [w,neg_mul_neg,neg_sq]
  ring

end Six

private theorem center_variance60 {a s x : ℝ} (z : ℕ → ℝ) (m : ℝ)
    (hv : s^2 ≤ 1 - 0.60*a^2)
    (hc : (∑ i ∈ range 8, ((z i - m)^2 - 0.60*a^2) * pdf (x + z i)) ≤ 0) :
    second (range 8) z x * mass (range 8) z x - first (range 8) z x ^ 2 ≤
      (1 - s ^ 2) * mass (range 8) z x ^ 2 := by
  have hp : (range 8).Nonempty := ⟨0,mem_range.mpr (by decide)⟩
  have hc' : second (range 8) z x - 2*m*first (range 8) z x +
      (m^2 - 0.60*a^2)*mass (range 8) z x ≤ 0 := by
    refine le_trans (le_of_eq ?_) hc
    unfold second first mass
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hs : 0.60*a^2 ≤ 1-s^2 := by linarith only [hv]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hc' (mass_pos hp z x).le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg (mass (range 8) z x)),
    sq_nonneg (first (range 8) z x - m * mass (range 8) z x)]

theorem variance60 : Var 0.60 := by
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
  obtain ⟨m,hm⟩ := Six.anySign (l:=-a*(x+b)) (h:=a^2/2)
    (by positivity) (by linarith only [ha']) hr hr' t ht hlo hhi hdiff
  apply center_variance60 z (b+a*m) hv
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

#print axioms variance60
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
end
end
