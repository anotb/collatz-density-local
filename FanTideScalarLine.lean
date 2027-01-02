module
public import FanTideScalarBase

/-! Tangents to the entropy polynomial on the unit interval. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Scalar
set_option maxHeartbeats 2400000

section Numeric
variable {K : Type} [Field K] [LinearOrder K]

def tail (p x : K) : K :=
  (3*p^2*x-2*p^3)/30 +
  (4*p^3*x-3*p^4)/56 +
  (5*p^4*x-4*p^5)/90 +
  (6*p^5*x-5*p^6)/132 +
  (7*p^6*x-6*p^7)/182 +
  (8*p^7*x-7*p^8)/240 +
  (9*p^8*x-8*p^9)/306 +
  (10*p^9*x-9*p^10)/380

def line (a b h p x : K) : K :=
  (a-h/2+max 0 (b-h/12))*x + min 0 (b-h/12)*(2*p*x-p^2) - h*tail p x

def upper (a b h p : K) : K := max (line a b h p 0) (line a b h p 1)
end Numeric

theorem tangent {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (n : ℕ) :
    ((n : ℝ)+1)*p^n*x-n*p^(n+1) ≤ x^(n+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have inc : 0 ≤ (x^(n+1)-p^(n+1))*(x-p) := by
      rcases le_total p x with he|he
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp he _)) (sub_nonneg.mpr he)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx he _))
          (sub_nonpos.mpr he)
    rw [Nat.cast_succ]
    have hs := mul_le_mul_of_nonneg_left ih hp
    simp only [pow_succ] at inc hs ⊢
    linarith only [hs, inc]

private theorem tail_bound {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    x/2+x^2/12+tail p x ≤ poly x := by
  unfold tail poly
  have a := tangent hx hp 2
  have b := tangent hx hp 3
  have c := tangent hx hp 4
  have d := tangent hx hp 5
  have e := tangent hx hp 6
  have f := tangent hx hp 7
  have g := tangent hx hp 8
  have i := tangent hx hp 9
  norm_num at a b c d e f g i
  linarith only [a,b,c,d,e,f,g,i]

private theorem line_bound {a b h p x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    (hp : 0 ≤ p) (hh : 0 ≤ h) :
    a*x+b*x^2-h*poly x ≤ line a b h p x := by
  have h1 := mul_le_mul_of_nonneg_left (tail_bound hx hp) hh
  unfold line
  rcases le_total 0 (b-h/12) with he|he
  · rw [max_eq_right he,min_eq_left he]
    have h2 := mul_nonneg he (mul_nonneg hx (sub_nonneg.mpr hu))
    linarith only [h1,h2]
  · rw [max_eq_left he,min_eq_right he]
    have h2 := mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg (x-p))
    linarith only [h1,h2]

private theorem endpoints {a b h p x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    line a b h p x ≤ upper a b h p := by
  have hm : line a b h p x =
      (1-x)*line a b h p 0+x*line a b h p 1 := by
    unfold line tail
    ring
  rw [hm]
  have h0 : line a b h p 0 ≤ upper a b h p := le_max_left _ _
  have h1 : line a b h p 1 ≤ upper a b h p := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h1 hx]

theorem upper_bound {a b h p z : ℝ} (hz : |z| ≤ 1) (hp : 0 ≤ p) (hh : 0 ≤ h) :
    a*z^2+b*z^4 ≤ h*Forecast.entropyBit z+upper a b h p := by
  have hu : z^2 ≤ 1 := by
    have ha := abs_le.mp hz
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ha.2)]
  have h0 := (line_bound (a:=a) (b:=b) (sq_nonneg z) hu hp hh).trans
    (endpoints (sq_nonneg z) hu)
  linarith only [h0,mul_le_mul_of_nonneg_left (entropy_lower hz) hh]

#print axioms upper_bound
end CollatzLocal.TritCube.Path.Fan.Tide.Scalar
end
end
