module
public import D37DeltaOctVarScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpolate a fixed center between two linear tilts.
A supporting line compares the convex combination of the exponential factors
with its common value at the two zeros of the quadratic. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Tilt
open Finset Real

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem two_zeros {d D : ℝ} {f : ℝ → ℝ} (hd : 0 < d)
    (hleft : f (-d) = D) (hright : f d = D)
    (hs : ∀ x, ∃ m : ℝ, ∀ y, f x + m * (y - x) ≤ f y) (x : ℝ) :
    (x^2 - d^2) * D ≤ (x^2 - d^2) * f x := by
  rcases le_total d x with hx | hx
  · obtain ⟨m,hm⟩ := hs d
    have h : 0 ≤ m := by
      by_contra hn
      have hn := lt_of_not_ge hn
      have h' := hm (-d)
      rw [hright,hleft] at h'
      linarith only [h',mul_pos_of_neg_of_neg hn (by linarith only [hd] : -d-d<0)]
    have hle : D ≤ f x := by
      have h' := hm x
      rw [hright] at h'
      linarith only [h',mul_nonneg h (sub_nonneg.mpr hx)]
    exact mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (pow_le_pow_left₀ hd.le hx 2))
  rcases le_total x (-d) with hy | hy
  · obtain ⟨m,hm⟩ := hs (-d)
    have h : m ≤ 0 := by
      by_contra hn
      have hn := lt_of_not_ge hn
      have h' := hm d
      rw [hleft,hright] at h'
      linarith only [h',mul_pos hn (by linarith only [hd] : 0 < d - -d)]
    have hle : D ≤ f x := by
      have h' := hm x
      rw [hleft] at h'
      linarith only [h',mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr hy)]
    have hsq := pow_le_pow_left₀ hd.le (by linarith only [hy] : d ≤ -x) 2
    rw [neg_sq] at hsq
    exact mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hsq)
  have hsq := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hy,hx⟩) 2
  rw [sq_abs] at hsq
  apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr hsq)
  obtain ⟨m,hm⟩ := hs x
  rcases le_total 0 m with h | h
  · have h' := hm d
    rw [hright] at h'
    linarith only [h',mul_nonneg h (sub_nonneg.mpr hx)]
  have h' := hm (-d)
  rw [hleft] at h'
  linarith only [h',mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr hy)]

private theorem supporting_exp {a : ℝ} (ha : 0 ≤ a) (b x y : ℝ) :
    a * exp (b*x) + a * exp (b*x) * b * (y-x) ≤ a * exp (b*y) := by
  calc
    _ = a * exp (b*x) * ((b*y-b*x)+1) := by ring
    _ ≤ a * exp (b*x) * exp (b*y-b*x) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (mul_nonneg ha (exp_pos _).le)
    _ = _ := by rw [mul_assoc,← Real.exp_add,show b*x+(b*y-b*x)=b*y by ring]

private def gap (d u : ℝ) := exp (u*d) - exp (-u*d)

private def envelope (d u v x : ℝ) :=
  gap d v * exp (-u*x) + gap d u * exp (v*x)

private theorem envelope_end (d u v : ℝ) :
    envelope d u v d = gap d (u+v) := by
  unfold envelope gap
  simp only [sub_mul,← Real.exp_add]
  ring_nf

private theorem envelope_bound {d u v : ℝ} (hd : 0 < d)
    (hu : 0 ≤ gap d u) (hv : 0 ≤ gap d v) (x : ℝ) :
    (x^2 - d^2) * gap d (u+v) ≤ (x^2 - d^2) * envelope d u v x := by
  refine two_zeros hd ?_ (envelope_end d u v) ?_ x
  · rw [add_comm u v,← envelope_end]
    unfold envelope
    rw [neg_mul_neg,mul_neg,neg_mul v d,add_comm]
  intro z
  refine ⟨gap d v * exp (-u*z) * (-u) + gap d u * exp (v*z) * v,?_⟩
  intro y
  unfold envelope
  linarith only [supporting_exp hv (-u) z y,supporting_exp hu v z y]

private theorem change_tilt {a l r : ℝ} (e : a+l = r) (h c x : ℝ) :
    exp (a*(x-c)) * w l h x = exp (-a*c) * w r h x := by
  unfold w
  rw [← Real.exp_add,← Real.exp_add,← e]
  congr 1
  ring

theorem interpolate {l₀ l₁ l h c : ℝ} (t : ℕ → ℝ) (hl : l₀ ≤ l) (hr : l ≤ l₁)
    (h0 : (∑ i ∈ range 8, ((t i - c)^2 - 0.60) * w l₀ h (t i)) ≤ 0)
    (h1 : (∑ i ∈ range 8, ((t i - c)^2 - 0.60) * w l₁ h (t i)) ≤ 0) :
    (∑ i ∈ range 8, ((t i - c)^2 - 0.60) * w l h (t i)) ≤ 0 := by
  rcases hl.eq_or_lt with he | hlt
  · subst l; exact h0
  let d : ℝ := √0.60
  let u := l-l₀
  let v := l₁-l
  have hd : 0 < d := by unfold d; positivity
  have hd2 : d^2 = 0.60 := Real.sq_sqrt (by norm_num)
  have hu : 0 < u := sub_pos.mpr hlt
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have hp {z : ℝ} (hz : 0 < z) : 0 < gap d z :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith only [mul_pos hz hd]))
  have hgu := (hp hu).le
  have hgv : 0 ≤ gap d v :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [mul_nonneg hv hd.le]))
  have hD := hp (add_pos_of_pos_of_nonneg hu hv)
  have point (x : ℝ) :
      gap d (u+v) * (((x-c)^2-0.60) * w l h x) ≤
      (gap d v * exp (u*c)) * (((x-c)^2-0.60) * w l₀ h x) +
      (gap d u * exp (-v*c)) * (((x-c)^2-0.60) * w l₁ h x) := by
    have hq := envelope_bound hd hgu hgv (x-c)
    rw [hd2] at hq
    have hA := change_tilt (show -u+l=l₀ by unfold u; ring) h c x
    rw [neg_neg] at hA
    have hB := change_tilt (show v+l=l₁ by unfold v; ring) h c x
    calc
      _ = (((x-c)^2-0.60)*gap d (u+v)) * w l h x := by ring
      _ ≤ (((x-c)^2-0.60)*envelope d u v (x-c)) * w l h x :=
        mul_le_mul_of_nonneg_right hq (exp_pos _).le
      _ = _ := by
        rw [mul_assoc,envelope,add_mul,mul_assoc (gap d v),mul_assoc (gap d u),hA,hB]
        ring
  apply le_of_mul_le_mul_left _ hD
  rw [mul_zero,mul_sum]
  refine (sum_le_sum (s:=range 8) (fun i _ => point (t i))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hgv (exp_pos _).le) h0)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hgu (exp_pos _).le) h1)

#print axioms interpolate
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Tilt
end
end
