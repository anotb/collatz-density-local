module
public import FanTideScalarLine

/-! A rational check for the two-bias entropy bound. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Scalar
set_option maxHeartbeats 2400000

section Numeric
variable {K : Type} [Field K] [LinearOrder K]

def lin (s e d m r : K) : K := s+(if r ≤ 0 then e else r*e/2)+m*d/2

def score (s c e d h l m r p t : K) : K :=
  upper (lin s e d m r) (c+e/(2*r)) h p + upper (d/(2*m)) 0 l t

end Numeric

def check (s c e d h l fee m r p t : ℚ) : Bool :=
  decide (0 ≤ h ∧ 0 ≤ l ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 < m ∧ 0 ≤ r ∧ 0 ≤ p ∧ 0 ≤ t ∧
    score s c e d h l m r p t ≤ fee)

private theorem mixed {z v m : ℝ} (hm : 0 < m) :
    |z| * |v| ≤ m*z^2/2+v^2/(2*m) := by
  have h := sq_nonneg (m*|z|-|v|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at h
  field_simp
  linarith only [h]

private theorem cubic {z e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) (hz : |z| ≤ 1) :
    e*|z|^3 ≤ (if r ≤ 0 then e else r*e/2)*z^2+e/(2*r)*z^4 := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,ite_eq_left le_rfl,mul_zero,div_zero,zero_mul,add_zero,pow_succ,sq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg z) hz) he
  · rw [ite_eq_right h.not_ge]
    have hs := mixed (z:=z) (v:=z^2) h
    rw [abs_of_nonneg (sq_nonneg z)] at hs
    rw [show |z|^3 = |z| * z^2 by rw [pow_succ,sq_abs,mul_comm]]
    exact (mul_le_mul_of_nonneg_left hs he).trans_eq (by ring)

theorem sound {s c e d h l fee m r p t : ℝ}
    (hh : 0 ≤ h) (hl : 0 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e) (hm : 0 < m)
    (hr : 0 ≤ r) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hfee : score s c e d h l m r p t ≤ fee) : Holds s c e d h l fee := by
  intro z v hz hv
  have ha := upper_bound (a:=lin s e d m r) (b:=c+e/(2*r)) hz hp hh
  have hb := upper_bound (a:=d/(2*m)) (b:=0) hv ht hl
  have hc := cubic he hr hz
  have hmix := mul_le_mul_of_nonneg_left (mixed (z:=z) (v:=v) hm) hd
  unfold score at hfee
  unfold lin at ha hfee
  rw [mul_assoc d]
  refine (add_le_add (add_le_add le_rfl hc) hmix).trans ?_
  refine le_trans (le_of_eq ?_) ((add_le_add ha hb).trans ?_)
  · ring
  · linarith only [hfee]

private theorem line_cast (a b h p x : ℚ) :
    ((line a b h p x : ℚ) : ℝ) = line (a:ℝ) b h p x := by
  unfold line tail
  push_cast
  rfl

private theorem upper_cast (a b h p : ℚ) :
    ((upper a b h p : ℚ) : ℝ) = upper (a:ℝ) b h p := by
  unfold upper
  rw [Rat.cast_max,line_cast,line_cast,Rat.cast_zero,Rat.cast_one]

private theorem score_cast (s c e d h l m r p t : ℚ) :
    ((score s c e d h l m r p t : ℚ) : ℝ) = score (s:ℝ) c e d h l m r p t := by
  unfold score
  rw [Rat.cast_add,upper_cast,upper_cast]
  unfold lin
  split_ifs with he hg hg
  · push_cast
    rfl
  · exact False.elim (hg (by exact_mod_cast he))
  · exact False.elim (he (by exact_mod_cast hg))
  · push_cast
    rfl

theorem certified {s c e d h l fee m r p t : ℚ}
    (ok : check s c e d h l fee m r p t = true) : Holds s c e d h l fee := by
  unfold check at ok
  obtain ⟨hh,hl,hd,he,hm,hr,hp,ht,hfee⟩ := of_decide_eq_true ok
  have hv := (Rat.cast_le (K:=ℝ)).mpr hfee
  rw [score_cast] at hv
  exact sound (by exact_mod_cast hh) (by exact_mod_cast hl) (by exact_mod_cast hd)
    (by exact_mod_cast he) (by exact_mod_cast hm) (by exact_mod_cast hr)
    (by exact_mod_cast hp) (by exact_mod_cast ht) hv

#print axioms sound
#print axioms certified
end CollatzLocal.TritCube.Path.Fan.Tide.Scalar
end
end
