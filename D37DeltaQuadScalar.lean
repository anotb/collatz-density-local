module
public import D37DeltaQuadOpt
public import D37DeltaQuadType
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two cuts at the ends of a missing diagonal have the same
Gaussian translation, with opposite signs in the exponent. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
open Real Gauss
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

private theorem limit {a d : ℝ} (had : d*a ≤ 39/100) :
    exp (d*a/2) ≤ 61/50 := by
  apply (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by decide : (5:ℕ) ≠ 0)).mp
  have h : exp (5 * (d*a/2)) * (1 + 1/40) ≤ exp 1 := by
    refine (mul_le_mul_of_nonneg_left (show 1 + 1/40 ≤ exp (1/40) by
      linarith only [add_one_le_exp (1/40)]) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [had])
  rw [← exp_nat_mul]
  norm_num
  linarith only [h, exp_one_lt_d9]

private theorem separated {u t : ℝ} {r : ℕ} (hl : 1 ≤ u) (hu : u ≤ 61/50)
    (hc : (r=2 ∧ t ≤ 2) ∨ (r=3 ∧ t ≤ 1)) : t * (u^(r+1) - 1)^2 < u^2 := by
  have hp : 1 ≤ u^(r+1) := one_le_pow₀ hl
  have hx : 50/61*u ≤ 1 := by linarith only [hu]
  have h1 : u^2 ≤ (61/50:ℝ)^2 := pow_le_pow_left₀ (by linarith) hu _
  have h2 : u^3 ≤ (61/50:ℝ)^3 := pow_le_pow_left₀ (by linarith) hu _
  have hn : 0 < u := by linarith only [hl]
  rcases hc with ⟨rfl,ht'⟩|⟨rfl,ht'⟩
  · have h : u^(2+1)-1 ≤ 7/10*u := by
      nlinarith only [hx,mul_le_mul_of_nonneg_right h1 hn.le,hn]
    refine (mul_le_mul ht' (pow_le_pow_left₀ (sub_nonneg.mpr hp) h 2)
      (sq_nonneg _) (by norm_num)).trans_lt ?_
    nlinarith only [sq_pos_of_pos hn]
  · have h : u^(3+1)-1 < u := by
      rw [pow_succ]
      calc
        _ ≤ (61/50:ℝ)^3*u - 50/61*u := sub_le_sub (mul_le_mul_of_nonneg_right h2 hn.le) hx
        _ < u := by linarith only [hn]
    refine (mul_le_mul_of_nonneg_right ht' (sq_nonneg _)).trans_lt ?_
    rw [one_mul]
    exact pow_lt_pow_left₀ h (sub_nonneg.mpr hp) (by decide)

private theorem product {p q b e y z u v l h : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) (hy : 0 < y) (hz : 0 < z)
    (h₀ : y ≤ l*(e-p)) (h₁ : z ≤ h*(b-q)) (hn : 0 ≤ l*h)
    (he : e*b = v^2*(p*q)) (hmin : u^2*(p*q) ≤ y*z)
    (ht : l*h*(v-1)^2 < u^2) : False := by
  have aux : 2*v*p*q ≤ p*b+e*q := by
    apply le_of_mul_le_mul_right _ hb
    have hz' : e*b*q = v^2*(p*q)*q := congrArg (fun x : ℝ => x*q) he
    nlinarith only [mul_nonneg hp.le (sq_nonneg (b-v*q)), hz']
  have hc : (e-p)*(b-q) ≤ (v-1)^2*(p*q) := by linarith only [he,aux]
  apply (not_lt_of_ge hmin)
  calc
    _ ≤ l*(e-p)*(h*(b-q)) := mul_le_mul h₀ h₁ hz.le (hy.le.trans h₀)
    _ = l*h*((e-p)*(b-q)) := by ring
    _ ≤ l*h*((v-1)^2*(p*q)) := mul_le_mul_of_nonneg_left hc hn
    _ < _ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right ht (mul_pos hp hq)

theorem no_gap {L : Line} {a d l h : ℝ} {r : ℕ}
    (ha : 0 < a) (hd : 4*a < d) (had : d*a ≤ 39/100)
    (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hc : (r=2 ∧ l*h ≤ 2) ∨ (r=3 ∧ l*h ≤ 1))
    (h₀ : L.p a 1 ≤ l * (L.q a d 0 - L.p a 0))
    (h₁ : L.q a d r ≤ h * (L.p a (r+1) - L.q a d (r+1))) : False := by
  let u := exp (d*a/2)
  have hd' : 0 < d := by linarith only [ha,hd]
  have hu : 1 ≤ u := one_le_exp (by positivity)
  have sep := separated hu (limit had) hc
  refine product (L.p_pos _ _) (L.q_pos _ _ _) (L.p_pos _ _) (L.p_pos _ _) (L.q_pos _ _ _)
    h₀ h₁ (mul_nonneg hl hh) ?_ ?_ sep
  · have e : (u^(r+1))^2 = exp (↑(r+1:ℕ) * d*a) := by
      unfold u
      rw [← exp_nat_mul,← exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [e]
    generalize (r+1:ℕ) = k
    have eq : exp (-((L.x+0*a+d)^2)/2) * exp (-((L.x+k*a)^2)/2) =
        exp (↑k*d*a)*(exp (-((L.x+0*a)^2)/2)*exp (-((L.x+k*a+d)^2)/2)) := by
      rw [← exp_add,← exp_add,← exp_add]
      congr 1
      ring
    simp only [Line.q,Line.p,pdf_eq,Nat.cast_zero]
    have hh' := congrArg (fun z : ℝ => (L.coeff * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2) * z) eq
    linarith only [hh']
  · have e : u^2 = exp (d*a) := by
      unfold u
      rw [← exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [e]
    have hx :
        exp (d*a)*(exp (-((L.x+0*a)^2)/2)*exp (-((L.x+((r:ℝ)+1)*a+d)^2)/2)) ≤
          exp (-((L.x+1*a)^2)/2)*exp (-((L.x+(r:ℝ)*a+d)^2)/2) := by
      rw [← exp_add,← exp_add,← exp_add, exp_le_exp]
      have hr : 0 ≤ (r:ℝ) := by positivity
      nlinarith only [mul_nonneg hr (sq_nonneg a)]
    have hg := mul_le_mul_of_nonneg_left hx
      (mul_nonneg L.pos.le (sq_nonneg (Real.sqrt (2*Real.pi))⁻¹))
    simp only [Line.q,Line.p,pdf_eq,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
    linarith only [hg]

#print axioms no_gap
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
end
end
