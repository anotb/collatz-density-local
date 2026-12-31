module
public import D37DeltaNovAngleLog
public import D37DeltaNovAngleScale

/-! A numerical test for the seven angular scales. All comparisons use
integer arithmetic before converting the result to a Gaussian radius. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.NovAngle
open Real
open Clip.Oct (score rate score_nonneg)
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private def Valid (v s p : ℕ) : Prop :=
  2 ≤ v ∧ 10 ≤ p ∧
  40*559^2 ≤ (s+p)*500^2 ∧
  6*559*entry v ≤ (s+p)*500^2 ∧
  (entry v)^2*((s+4)*den (s+3) 1 + num (s+3) 1) ≤
    (500*v)^2*(s+2+p)*den (s+3) 1

private instance (v s p : ℕ) : Decidable (Valid v s p) := by unfold Valid; infer_instance

private theorem scales {v : ℕ} (h : allowed v) : Valid v (start v) (pad v) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem price {a b n l d z : ℕ} (hb : 0 < b) (ha : b ≤ a)
    (hc : d^2*(n * den a b + l * num a b) ≤ z * den a b) :
    (d:ℝ)^2*((n:ℝ)+(l:ℝ)*log ((a:ℝ)/b)) ≤ (z:ℝ) := by
  have hd : (0:ℝ) < den a b := Nat.cast_pos.mpr (den_pos hb)
  have hl := mul_le_mul_of_nonneg_right (log_bound hb ha) hd.le
  rw [div_mul_cancel₀ _ hd.ne'] at hl
  have h : (d:ℝ)^2*((n:ℝ)*den a b+(l:ℝ)*num a b) ≤ (z:ℝ)*den a b := by exact_mod_cast hc
  apply (mul_le_mul_iff_left₀ hd).mp
  linarith only [h,mul_le_mul_of_nonneg_left hl
    (mul_nonneg (sq_nonneg (d:ℝ)) (Nat.cast_nonneg (α:=ℝ) l))]

private theorem entry_real (k : ℕ) : (entry k:ℝ) = 500*score k := by
  unfold entry score
  push_cast
  ring

private theorem regular {v s p : ℕ} (h : Valid v s p) : Regular v s p := by
  obtain ⟨hv,hp,hs,hg,hf⟩ := h
  refine ⟨hv,hp,?_,?_,?_⟩
  · have hs' : (40:ℝ)*559^2 ≤ ((s:ℝ)+p)*500^2 := by exact_mod_cast hs
    unfold rate
    linarith only [hs']
  · have hg' : (6:ℝ)*559*(entry v:ℝ) ≤ ((s:ℝ)+p)*500^2 := by exact_mod_cast hg
    rw [entry_real] at hg'
    unfold rate
    linarith only [hg']
  · have h := price (a:=s+3) (b:=1) (n:=s+4) (l:=1) (d:=entry v)
      (z:=(500*v)^2*(s+2+p)) (by decide) (by omega) (by simpa only [one_mul] using hf)
    rw [entry_real] at h
    push_cast at h
    rw [div_one,one_mul] at h
    unfold Binary.den
    push_cast
    rw [show (s:ℝ)+2+1=(s:ℝ)+3 by ring]
    linarith only [h]

private theorem root {g x : ℝ} {c : ℕ} (hg : 0 < g) (hx : 0 ≤ x)
    (h : (c:ℝ)^2*g ≤ (1024*x)^2) :
    (c:ℝ)/512 ≤ x * Real.sqrt (4/g) := by
  apply (sq_le_sq₀ (by positivity) (mul_nonneg hx (by positivity))).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [h]

theorem bound {m k c : ℕ} (h : Angle m k c) : Clip.Radius m k ((c:ℝ)/512) := by
  obtain ⟨_,ht,hk,hc⟩ := h
  have hr := regular (scales hk)
  by_cases hl : m < start k
  · rw [ite_eq_left hl] at hc
    have hs := price (a:=m+1) (b:=1) (n:=m+2) (l:=1) (d:=c) (z:=(1024*k)^2)
      (by decide) (by omega) (by simpa only [one_mul] using hc)
    push_cast at hs
    rw [div_one,one_mul] at hs
    exact Clip.thin (root (Binary.pos m) (Nat.cast_nonneg k) hs) (Binary.radius m k)
  rw [ite_eq_right hl] at hc
  have hb := hr.base
  have hm := le_of_not_gt hl
  have hs := price (a:=m+pad k-6) (b:=start k+pad k-6) (n:=m+pad k)
    (l:=3) (d:=500*c) (z:=(1024*entry k)^2) (by omega) (by omega) hc
  rw [Nat.cast_sub (show 6 ≤ m+pad k by omega),
      Nat.cast_sub (show 6 ≤ start k+pad k by omega)] at hs
  push_cast at hs
  rw [entry_real] at hs
  refine Clip.thin (root (scale_pos hb hm) (score_nonneg k) ?_) (radius hr hm ht le_rfl)
  unfold scale
  linarith only [hs]

#print axioms scales
#print axioms bound
end CollatzLocal.Narrow.DensityRoute.Port.NovAngle
end
end
