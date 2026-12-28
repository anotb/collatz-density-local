module
public import D37CurvatureLiteMachine
public import D37ClipLiteScale
public import Mathlib.Tactic.FieldSimp

/-! Convert an integer angular cover to independently requested
nonnegative Gaussian shifts, allowing a single rescaling for every
window of the original profile. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman

open Clip
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {b : Part} {bs : List Part} {m c p t s q r : ℕ}

def price (c p : ℕ) : ℝ := (c:ℝ)/(512*p)

theorem price_nonneg (c p : ℕ) : 0 ≤ price c p := by unfold price; positivity

theorem den_pos (f : Frame) : 0 < (den f : ℝ) := by
  apply Nat.cast_pos.mpr
  unfold den
  split <;> omega

theorem mesh {w z : ℝ} {N : ℕ} (hw : 0 ≤ w) (hz : 0 ≤ z) (hu : z ≤ w*N) :
    ∃ u : ℕ, u ≤ N ∧ w*u ≤ z ∧ z ≤ w*(u+1) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero,mul_zero] at hu
    exact ⟨0,le_rfl,by simp [hz],by simp; linarith⟩
  | succ N ih =>
    by_cases he : z ≤ w*N
    · obtain ⟨u,h,h₁,h₂⟩ := ih he
      exact ⟨u,by omega,h₁,h₂⟩
    exact ⟨N,by omega,(not_le.mp he).le,by simpa using hu⟩

theorem scale (hp : 0 < p)
    (hn : b.e-t ≤ 3400) (h5 : b.f.v=5 → b.e-t=64)
    (he : (1000*c)^2*Slack b t ≤ (512*p)^2*den b.f) :
    4*price c p ^ 2 * 1000^2 ≤ alpha (b.e-t)^2 * den b.f := by
  have bound : 4 ≤ alpha (b.e-t)^2*(Slack b t:ℝ) := by
    by_cases hv : b.f.v = 5
    · rw [Slack,ite_eq_left hv,h5 hv]
      norm_num
      exact alpha_upper
    simpa only [Slack,ite_eq_right hv,Nat.cast_add,Nat.cast_ofNat] using alpha_width hn
  have cost : price c p ^ 2 * 1000^2 * Slack b t ≤ (den b.f:ℝ) := by
    have x : (1000*(c:ℝ))^2*(Slack b t:ℝ) ≤ (512*(p:ℝ))^2*(den b.f:ℝ) := by
      exact_mod_cast he
    unfold price
    field_simp
    linarith only [x]
  linarith only [mul_le_mul_of_nonneg_right bound
    (show 0 ≤ price c p ^ 2 * 1000^2 by positivity),
    mul_le_mul_of_nonneg_left cost (sq_nonneg (alpha (b.e-t)))]

theorem allocate {a d : ℝ}
    (fit : Fits m c p t (b::bs)) (hp : 0 < p)
    (play : Game (frames (b::bs)) s q)
    (hab : a^2+d^2 ≤ (price c p*q)^2) :
    ∃ y r : ℕ, d ≤ price c p*y ∧ a ≤ (r:ℝ)/1000*alpha (b.e-t) ∧
      Epoch b.f (fun z => Game (frames bs) (next b.f (frames bs) z) y) s r := by
  rw [Fits] at fit
  obtain ⟨_,he,hm,_,h5,hc,_⟩ := fit
  have hn : b.e-t ≤ 3400 := by omega
  have hα := alpha_pos hn
  have hS := scale hp hn h5 hc
  have hp₀ := price_nonneg c p
  have hd : d^2 ≤ price c p ^ 2*((q^2 : ℕ):ℝ) := by
    push_cast
    linarith only [hab,sq_nonneg a]
  obtain ⟨u,hu,lo,hi⟩ := mesh (w:=price c p ^ 2) (sq_nonneg _) (sq_nonneg d) hd
  change Game (b.f::frames bs) s q at play
  rw [Game] at play
  obtain ⟨y,r,hy,hr,epoch⟩ := play u hu
  refine ⟨y,r,?_,?_,epoch⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    have hdy : d^2 ≤ price c p ^ 2*((min (u+1) (q^2) : ℕ):ℝ) := by
      rcases le_total (u+1) (q^2) with h|h
      · rw [min_eq_left h,Nat.cast_add,Nat.cast_one]
        exact hi
      · rw [min_eq_right h]
        exact hd
    exact hdy.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hy) (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  have hn' := den_pos b.f
  have cost : (q:ℝ)^2*den b.f ≤ (u:ℝ)*den b.f+4*(r:ℝ)^2 := by exact_mod_cast hr
  have hs : a^2*den b.f ≤ 4*(r:ℝ)^2*price c p ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right hab hn'.le,
      mul_le_mul_of_nonneg_right lo hn'.le, mul_le_mul_of_nonneg_right cost (sq_nonneg (price c p))]
  apply le_of_mul_le_mul_right _ hn'
  linarith only [hs, mul_le_mul_of_nonneg_right hS (sq_nonneg (r:ℝ))]

#print axioms scale
#print axioms allocate
end CollatzLocal.Narrow.DensityRoute.Port.Bellman
end
end
