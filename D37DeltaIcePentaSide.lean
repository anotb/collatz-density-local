module
public import D37DeltaIcePentaType
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Opposite end inequalities for the five-level Gaussian comparison.
Translation changes the density ratio by at most exp(3da) < 9/4.
The last polynomial comparison is affine in the multiplicity b. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
open Real Gauss
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

private theorem limit {x : ℝ} (hx : x ≤ 3*(26/100)) : exp x < 9/4 := by
  apply (pow_lt_pow_iff_left₀ (exp_pos _).le (by norm_num) (by decide : (5:ℕ) ≠ 0)).mp
  rw [← exp_nat_mul]
  calc
    _ ≤ exp ((↑(4:ℕ):ℝ)*1) := exp_le_exp.mpr (by push_cast; linarith only [hx])
    _ = exp 1 ^ 4 := exp_nat_mul _ _
    _ ≤ (11/4:ℝ)^4 := pow_le_pow_left₀ (exp_pos _).le
      (by linarith only [Real.exp_one_lt_d9]) _
    _ < _ := by norm_num

private theorem polynomial {u v b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hb : 1 ≤ b) (ht : b ≤ 5) :
    9*v*(b*u+v) ≤ 4*(u+3*v)*(u+b*v) := by
  have h₁ : 0 ≤ 4*u^2 + 7*u*v + 3*v^2 := by positivity
  have h₅ : 0 ≤ 4*u^2 - 13*u*v + 51*v^2 := by
    linarith only [sq_nonneg (2*u-4*v),mul_pos hu hv,sq_nonneg v]
  linarith only [mul_nonneg (sub_nonneg.mpr ht) h₁,mul_nonneg (sub_nonneg.mpr hb) h₅]

private theorem incompatible {p₀ p₁ p₂ p₃ p₄ q₀ q₂ q₃ q₄ b : ℝ}
    (hu : 0 < p₀) (hv : 0 < p₁) (hw : 0 < p₂) (hz : 0 < p₃) (hq : 0 < q₄)
    (hb : 1 ≤ b) (ht : b ≤ 5)
    (lo : 3*p₁ ≤ q₀-p₀) (hi : q₂+b*q₃+q₄ ≤ b*p₃+p₄)
    (e₂ : 4*(q₀*p₂) < 9*(p₀*q₂)) (e₃ : 4*(q₀*p₃) < 9*(p₀*q₃))
    (r₂ : p₀*p₃ ≤ p₁*p₂) (r₃ : p₀*p₄ ≤ p₁*p₃) : False := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have h : 4*(p₀+3*p₁)*(p₂+b*p₃) < 9*p₀*(b*p₃+p₄) := by
    linarith only [e₂,mul_lt_mul_of_pos_left e₃ hb',
      mul_le_mul_of_nonneg_right lo (show 0 ≤ p₂+b*p₃ by positivity),
      mul_le_mul_of_nonneg_left hi hu.le, mul_pos hu hq]
  linarith only [mul_lt_mul_of_pos_right h hv,
    mul_le_mul_of_nonneg_left r₂ (show 0 ≤ p₀+3*p₁ by positivity),
    mul_le_mul_of_nonneg_right r₃ hv.le,
    mul_le_mul_of_nonneg_right (polynomial hu hv hb ht) hz.le]

private def ray (x a P : ℝ) (i : ℕ) := P * pdf (x+i*a)

private theorem ray_pos (x a : ℝ) {P : ℝ} (hp : 0 < P) (i : ℕ) :
    0 < ray x a P i := mul_pos hp (pdf_pos _)

private theorem slope (x a P : ℝ) (i : ℕ) :
    ray x a P 0 * ray x a P (i+1) ≤ ray x a P 1 * ray x a P i := by
  have e : exp (-x^2/2) * exp (-(x+((i:ℝ)+1)*a)^2/2) ≤
      exp (-(x+a)^2/2) * exp (-(x+(i:ℝ)*a)^2/2) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (sq_nonneg a)]
  have h := mul_le_mul_of_nonneg_left e (sq_nonneg (P*(Real.sqrt (2*Real.pi))⁻¹))
  simp only [ray,pdf_eq,Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_mul,add_zero,one_mul]
  linarith only [h]

private theorem translated {x a d P Q : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hm : 0 ≤ d*a) (had : d*a ≤ 26/100) (i : ℕ) (hi : i ≤ 3) :
    4*(ray (x+d) a Q 0 * ray x a P i) < 9*(ray x a P 0 * ray (x+d) a Q i) := by
  have e : exp (-(x+d)^2/2) * exp (-(x+(i:ℝ)*a)^2/2) =
      exp ((i:ℝ)*(d*a)) * (exp (-x^2/2) * exp (-(x+d+(i:ℝ)*a)^2/2)) := by
    rw [← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  have g : ray (x+d) a Q 0 * ray x a P i =
      exp ((i:ℝ)*(d*a)) * (ray x a P 0 * ray (x+d) a Q i) := by
    simp only [ray,pdf_eq,Nat.cast_zero,zero_mul,add_zero]
    have h := congrArg (fun z : ℝ => (P*Q*(Real.sqrt (2*Real.pi))⁻¹^2)*z) e
    linarith only [h]
  have hx : (i:ℝ)*(d*a) ≤ 3*(26/100) :=
    mul_le_mul (by exact_mod_cast hi) had hm (by norm_num)
  rw [g]
  linarith only [mul_lt_mul_of_pos_right (limit hx)
    (mul_pos (ray_pos x a hp 0) (ray_pos (x+d) a hq i))]


private theorem pair {x a d P Q b : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (ha : 0 < a) (hd : 5*a < d) (had : d*a ≤ 26/100) (hb : 1 ≤ b) (hu : b ≤ 5)
    (lo : 3*ray x a P 1 ≤ ray (x+d) a Q 0 - ray x a P 0)
    (hi : ray (x+d) a Q 2 + b*ray (x+d) a Q 3 + ray (x+d) a Q 4 ≤
      b*ray x a P 3 + ray x a P 4) : False := by
  have hm : 0 ≤ d*a := mul_nonneg (by linarith only [ha,hd]) ha.le
  exact incompatible (ray_pos x a hp 0) (ray_pos x a hp 1) (ray_pos x a hp 2)
    (ray_pos x a hp 3) (ray_pos (x+d) a hq 4) hb hu lo hi
    (translated hp hq hm had 2 (by decide)) (translated hp hq hm had 3 (by decide))
    (slope x a P 2) (slope x a P 3)

theorem side26 {L : Line} {a d b : ℝ}
    (ha : 0 < a) (hd : 5*a < d) (had : d*a ≤ 26/100) (hb : 1 ≤ b) (hu : b ≤ 5)
    (lo : 3*L.p a 1 ≤ L.q a d 0 - L.p a 0)
    (hi : L.q a d 2 + b*L.q a d 3 + L.q a d 4 ≤ b*L.p a 3 + L.p a 4) : False := by
  have q (i : ℕ) : ray (L.x+d) a 1 i = L.q a d i := by
    rw [ray,one_mul,Line.q,show L.x+d+i*a=L.x+i*a+d by ring]
  have p (i : ℕ) : ray L.x a L.coeff i = L.p a i := rfl
  exact pair (x:=L.x) L.pos zero_lt_one ha hd had hb hu
    (by simpa only [p,q] using lo) (by simpa only [p,q] using hi)

private theorem reflect {x y : ℝ} (h : x = -y) : pdf x = pdf y := by
  rw [h,pdf_eq,pdf_eq,neg_sq]

theorem side_flip26 {L : Line} {a d b : ℝ}
    (ha : 0 < a) (hd : 5*a < d) (had : d*a ≤ 26/100) (hb : 1 ≤ b) (hu : b ≤ 5)
    (lo : 3*L.q a d 3 ≤ L.p a 4 - L.q a d 4)
    (hi : L.p a 2 + b*L.p a 1 + L.p a 0 ≤ b*L.q a d 1 + L.q a d 0) : False := by
  let x := -(L.x+4*a+d)
  have p (i : ℕ) (hi : i ≤ 4) : ray x a 1 i = L.q a d (4-i) := by
    rw [ray,one_mul,Line.q,Nat.cast_sub hi,Nat.cast_ofNat]
    apply reflect
    unfold x
    ring
  have q (i : ℕ) (hi : i ≤ 4) : ray (x+d) a L.coeff i = L.p a (4-i) := by
    rw [ray,Line.p,Nat.cast_sub hi,Nat.cast_ofNat]
    apply congrArg (fun z : ℝ => L.coeff*z)
    apply reflect
    unfold x
    ring
  refine pair (x:=x) zero_lt_one L.pos ha hd had hb hu ?_ ?_
  · rw [p 1 (by decide), q 0 (by decide), p 0 (by decide)]
    exact lo
  · rw [q 2 (by decide),q 3 (by decide),q 4 (by decide),p 3 (by decide),p 4 (by decide)]
    exact hi

theorem side {L : Line} {a d b : ℝ}
    (ha : 0 < a) (hd : 5*a < d) (had : d*a ≤ 22/100) (hb : 1 ≤ b) (hu : b ≤ 5)
    (lo : 3*L.p a 1 ≤ L.q a d 0 - L.p a 0)
    (hi : L.q a d 2 + b*L.q a d 3 + L.q a d 4 ≤ b*L.p a 3 + L.p a 4) : False :=
  side26 ha hd (by linarith only [had]) hb hu lo hi

theorem side_flip {L : Line} {a d b : ℝ}
    (ha : 0 < a) (hd : 5*a < d) (had : d*a ≤ 22/100) (hb : 1 ≤ b) (hu : b ≤ 5)
    (lo : 3*L.q a d 3 ≤ L.p a 4 - L.q a d 4)
    (hi : L.p a 2 + b*L.p a 1 + L.p a 0 ≤ b*L.q a d 1 + L.q a d 0) : False :=
  side_flip26 ha hd (by linarith only [had]) hb hu lo hi

#print axioms side26
#print axioms side_flip26
#print axioms side
#print axioms side_flip
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
end
