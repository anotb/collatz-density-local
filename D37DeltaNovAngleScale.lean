module
public import D37DeltaNovAngleBinary
public import D37DeltaOctBound

/-! The three-bit induction at an arbitrary admissible starting width.
The cap v fixes the scale throughout all branches with k ≤ v marks. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.NovAngle
open Real Clip
open Clip.Oct (rate score price_move rate_pos score_nonneg)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

structure Regular (v s p : ℕ) : Prop where
  cap : 2 ≤ v
  base : 10 ≤ p
  square : 40*rate^2 ≤ (s:ℝ)+p
  product : 6*rate*score v ≤ (s:ℝ)+p
  start : score v ^ 2 * Binary.den (s+2) ≤ (v:ℝ)^2 * ((s:ℝ)+2+p)

variable {v s p m k : ℕ}

def scale (s p m : ℕ) : ℝ :=
  (m:ℝ)+p+3*log (((m:ℝ)+p-6)/((s:ℝ)+p-6))

def gear (s p m : ℕ) := Real.sqrt (4/scale s p m)

theorem scale_floor (hp : 10 ≤ p) (hm : s ≤ m) : (m:ℝ)+p ≤ scale s p m := by
  have h : (10:ℝ) ≤ p := by exact_mod_cast hp
  have h' : (s:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (s:ℝ)+p-6 := by linarith only [h,Nat.cast_nonneg (α:=ℝ) s]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Real.log_nonneg ((one_le_div hpos).mpr (by linarith only [h']))))

theorem scale_pos (hp : 10 ≤ p) (hm : s ≤ m) : 0 < scale s p m := by
  have h : (10:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [h,scale_floor hp hm,Nat.cast_nonneg (α:=ℝ) m]

theorem gear_pos (hp : 10 ≤ p) (hm : s ≤ m) : 0 < gear s p m :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) (scale_pos hp hm))

theorem gear_sq (hp : 10 ≤ p) (hm : s ≤ m) : gear s p m ^ 2 = 4/scale s p m :=
  Real.sq_sqrt (div_nonneg (by norm_num) (scale_pos hp hm).le)

private theorem advance (hp : 10 ≤ p) (s m : ℕ) :
    scale s p m + 3 + 9/((m:ℝ)+p-3) ≤ scale s p (m+3) := by
  have h : (10:ℝ) ≤ p := by exact_mod_cast hp
  have hh (x : ℕ) : 0 < (x:ℝ)+p-6 := by linarith only [h,Nat.cast_nonneg (α:=ℝ) x]
  have hd : 0 < (m:ℝ)+p-3 := by linarith only [hh m]
  have hl := Real.log_le_sub_one_of_pos (div_pos (hh m) hd)
  rw [Real.log_div (hh m).ne' hd.ne'] at hl
  have he : ((m:ℝ)+p-6)/((m:ℝ)+p-3)-1 = -3/((m:ℝ)+p-3) := by field_simp; ring
  rw [he,neg_div] at hl
  unfold scale
  push_cast
  rw [show (m:ℝ)+3+p-6=(m:ℝ)+p-3 by ring,
      Real.log_div (hh m).ne' (hh s).ne',Real.log_div hd.ne' (hh s).ne']
  rw [show 9/((m:ℝ)+p-3) = 3*(3/((m:ℝ)+p-3)) by ring]
  linarith only [hl]

theorem step (hp : 10 ≤ p) (hm : s ≤ m) :
    (gear s p (m+3) / gear s p m)^2 ≤ 1 - 0.60*(rate * gear s p m)^2 := by
  have hu : (10:ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < (m:ℝ)+p-3 := by linarith only [hu,Nat.cast_nonneg (α:=ℝ) m]
  have hh : 9 ≤ (scale s p m - 3) * (9/((m:ℝ)+p-3)) := by
    rw [← mul_div_assoc,le_div_iff₀ hd]
    linarith only [scale_floor hp hm]
  have h := mul_le_mul_of_nonneg_left (advance hp s m)
    (show 0 ≤ scale s p m - 3 by linarith only [scale_floor hp hm,hd])
  have h₁ := scale_pos hp hm
  have h₂ := scale_pos hp (show s ≤ m+3 by omega)
  rw [div_pow,mul_pow,gear_sq hp hm,gear_sq hp (by omega)]
  unfold rate
  field_simp
  linarith only [hh,h,h₂]

theorem guard (h : Regular v s p) (hm : s ≤ m) (hk : k ≤ v) :
    (rate*gear s p m)^2 ≤ 1/10 ∧
    (score k * gear s p m) * (rate * gear s p m) ≤ 2/3 := by
  have hs : (s:ℝ) ≤ m := by exact_mod_cast hm
  have hu : score k ≤ score v := by
    unfold score
    exact add_le_add (Nat.cast_le.mpr hk) (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.sub_le_sub_right hk 2)) (by norm_num))
  have hx := scale_pos h.base hm
  rw [mul_pow,mul_mul_mul_comm (score k),← sq,gear_sq h.base hm]
  constructor
  · field_simp
    linarith only [h.square,scale_floor h.base hm,hs]
  · field_simp
    linarith only [h.product,scale_floor h.base hm,hs,mul_le_mul_of_nonneg_left hu rate_pos.le]

theorem ratio (hv : 2 ≤ v) (hk : k ≤ v) :
    score k * v ≤ (k:ℝ)*score v := by
  have h : (k:ℝ) ≤ v := by exact_mod_cast hk
  unfold score
  rcases le_or_gt k 2 with h'|h'
  · rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  rw [Nat.cast_sub hv,Nat.cast_sub h'.le]
  push_cast
  linarith only [h]

private theorem initial (h : Regular v s p) (hm : m ≤ s+2) :
    score v^2 * Binary.den m ≤ (v:ℝ)^2 * ((m:ℝ)+p) := by
  have hv : (v:ℝ) ≤ score v := by unfold score; exact le_add_of_nonneg_right (by positivity)
  have hh : (m:ℝ) ≤ (s:ℝ)+2 := by exact_mod_cast hm
  have hl := Real.log_le_log (by positivity : (0:ℝ)<m+1)
      (show (m:ℝ)+1 ≤ (s:ℝ)+2+1 by linarith only [hh])
  have hf := h.start
  unfold Binary.den at hf ⊢
  push_cast at hf
  have he := mul_le_mul_of_nonneg_left hl (sq_nonneg (score v))
  have hu := mul_le_mul_of_nonneg_left hh
    (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg v) hv 2))
  linarith only [hf,he,hu]

theorem early (h : Regular v s p) (hm : s ≤ m) (ht : m ≤ s+2) (hk : k ≤ v) :
    Radius m k (score k * gear s p m) := by
  have hp := Binary.pos m
  have hp' := scale_pos h.base hm
  have hv : 0 < (v:ℝ)^2 := by
    have : 0 < v := lt_of_lt_of_le (by decide) h.cap
    positivity
  have h₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (score_nonneg k) (Nat.cast_nonneg v)) (ratio h.cap hk) 2) hp.le
  have h₂ := mul_le_mul_of_nonneg_left (initial h ht) (sq_nonneg (k:ℝ))
  have hu : score k ^ 2 * Binary.den m ≤ (k:ℝ)^2 * ((m:ℝ)+p) := by
    apply (mul_le_mul_iff_right₀ hv).mp
    linarith only [h₁,h₂]
  have he := mul_le_mul_of_nonneg_left (scale_floor h.base hm) (sq_nonneg (k:ℝ))
  refine thin ?_ (Binary.radius m k)
  apply (sq_le_sq₀ (mul_nonneg (score_nonneg k) (gear_pos h.base hm).le)
    (mul_nonneg (by positivity) (Binary.apos m).le)).mp
  rw [mul_pow,gear_sq h.base hm,mul_pow,Binary.square]
  field_simp
  linarith only [hu,he]

theorem low (hp : 10 ≤ p) (hm : s ≤ m) (ht : m ≤ 960) (hk : k ≤ 2) :
    Radius m k (score k * gear s p m) := by
  have hu : Oct.Sharp.den m ≤ scale s p m := by
    linarith only [Oct.base_den ht,scale_floor hp hm,show (10:ℝ) ≤ p by exact_mod_cast hp]
  have he : score k = (k:ℝ) := by simp [score,Nat.sub_eq_zero_of_le hk]
  rw [he]
  refine thin ?_ (Oct.Sharp.radius m k)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_left (by norm_num) (Oct.Sharp.pos m) hu

theorem radius (h : Regular v s p) (hm : s ≤ m) (ht : m ≤ 960) (hk : k ≤ v) :
    Radius m k (score k * gear s p m) := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_cases hl : m ≤ s+2
    · exact early h hm hl hk
    by_cases h' : k ≤ 2
    · exact low h.base hm ht h'
    obtain ⟨n,rfl⟩ : ∃ n, m = n+3 := ⟨m-3,by omega⟩
    have hn : s ≤ n := by omega
    have gp := gear_pos h.base hn
    obtain ⟨ha,hb⟩ := guard h hn hk
    have he : score k * gear s p (n+3) =
        gear s p (n+3) / gear s p n * (score k * gear s p n) := by field_simp
    rw [he]
    refine Oct.lift Oct.cmp60 (by omega) (mul_pos rate_pos gp) ha
      (mul_nonneg (score_nonneg k) gp.le) hb (div_pos (gear_pos h.base hm) gp)
      (step h.base hn) ?_
    intro j hj
    refine thin ?_ (ih n (by omega) (k:=k-j) hn (by omega) (by omega))
    linarith only [mul_le_mul_of_nonneg_right (price_move (show j ≤ k by omega)) gp.le]

#print axioms step
#print axioms guard
#print axioms early
#print axioms radius
end CollatzLocal.Narrow.DensityRoute.Port.NovAngle
end
end
