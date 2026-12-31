module
public import D37DeltaQuadOpt
public import D37ClipTypes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two cuts at the ends of a missing diagonal have the same
Gaussian translation, with opposite signs in the exponent. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
open Real Gauss
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

private theorem limit22 {a d : ℝ} (had : d*a ≤ 22/100) :
    exp (d*a/2) ≤ 1117/1000 := by
  apply (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by decide : (9:ℕ) ≠ 0)).mp
  have h : exp (9 * (d*a/2)) * (1 + 1/100) ≤ exp 1 := by
    refine (mul_le_mul_of_nonneg_left (show 1 + 1/100 ≤ exp (1/100) by
      linarith only [add_one_le_exp (1/100)]) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [had])
  rw [← exp_nat_mul]
  norm_num
  linarith only [h, exp_one_lt_d9]

private theorem separated22 {u t : ℝ} {r : ℕ} (hl : 1 ≤ u) (hu : u ≤ 1117/1000)
    (hc : r=3 ∧ t ≤ 4) : t * (u^(r+1) - 1)^2 < u^2 := by
  obtain ⟨rfl,ht⟩ := hc
  have hp : 0 ≤ u^(3+1)-1 := sub_nonneg.mpr (one_le_pow₀ hl)
  have hn : 0 < u := by linarith only [hl]
  have h1 : 1000/1117*u ≤ 1 := by linarith only [hu]
  have h2 : u^3 ≤ (1117/1000:ℝ)^3 := pow_le_pow_left₀ hn.le hu _
  have hx : u^(3+1)-1 < 1/2*u := by
    rw [pow_succ]
    calc
      _ ≤ (1117/1000:ℝ)^3*u - 1000/1117*u :=
        sub_le_sub (mul_le_mul_of_nonneg_right h2 hn.le) h1
      _ < _ := by linarith only [hn]
  calc
    _ ≤ 4 * (u^(3+1)-1)^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ < 4 * (1/2*u)^2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hx hp (by decide)) (by norm_num)
    _ = u^2 := by ring

private theorem product22 {p q b e y z u v l h : ℝ}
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

private theorem scalar22 {L : Line} {a d l h : ℝ} {r : ℕ}
    (ha : 0 < a) (hd : 5*a < d) (had : d*a ≤ 22/100)
    (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hc : r=3 ∧ l*h ≤ 4)
    (h₀ : L.p a 1 ≤ l * (L.q a d 0 - L.p a 0))
    (h₁ : L.q a d r ≤ h * (L.p a (r+1) - L.q a d (r+1))) : False := by
  let u := exp (d*a/2)
  have hd' : 0 < d := by linarith only [ha,hd]
  have hu : 1 ≤ u := one_le_exp (by positivity)
  have sep := separated22 hu (limit22 had) hc
  refine product22 (L.p_pos _ _) (L.q_pos _ _ _) (L.p_pos _ _) (L.p_pos _ _) (L.q_pos _ _ _)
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

theorem no_gap22 {L : Line} {a d l h : ℝ}
    (ha : 0 < a) (hd : 5*a < d) (had : d*a ≤ 22/100)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hc : l*h ≤ 4)
    (h₀ : L.p a 1 ≤ l * (L.q a d 0 - L.p a 0))
    (h₁ : L.q a d 3 ≤ h * (L.p a 4 - L.q a d 4)) : False :=
  scalar22 (L:=L) (r:=3) ha hd had hl hh ⟨rfl,hc⟩ h₀ h₁

#print axioms no_gap22
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
end
