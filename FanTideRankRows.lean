module
public import FanTideMask
public import FanPlaneBase
public import FanMomentBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rank moments for a positive rational base. Each transition coefficient
is rounded upward before the two children are compared. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.RankCert

set_option maxHeartbeats 2500000

def up (a w : ℕ) := (a+w-1)/w

def table (L a b c e x : ℕ) : Plane.Coeff :=
  let w := L * maskWN x
  ⟨up (a * maskA x) w,up (b * maskA x) w,up (c * maskB x) w,0,e⟩

def Fits (P : ℕ → ℕ) (T : ℕ → Plane.Coeff) (U : ℕ) : Prop :=
  ∀ x, x%3 ≠ 0 →
    let q := T (x%729)
    1000000000 ≤ P x ∧ P x ≤ U ∧
      q.a + q.b*P (2*x) + q.c*P ((2*x-1)/3) ≤ q.d + q.e * P x

private theorem ceil_mul {w : ℕ} (hw : 0<w) (a : ℕ) : a ≤ w * up a w := by
  have he := Nat.mod_add_div (a+w-1) w
  have hm := Nat.mod_lt (a+w-1) hw
  unfold up
  omega

private theorem unpack {P : ℕ → ℕ} {L a b c e U : ℕ} (hL : 0 < L)
    (h : Fits P (table L a b c e) U) (x : ℕ) (hx : x%3 ≠ 0) :
    a*maskA x + b*maskA x*P (2*x) + c*maskB x*P ((2*x-1)/3) ≤
      (L * maskWN x)*(e*P x) := by
  have hu : 0 < L * maskWN x := Nat.mul_pos hL
    (lt_of_lt_of_le (by decide) (maskWN_lower x hx))
  have h3 : (x%729)%243=x%243 := Nat.mod_mod_of_dvd _ (by decide)
  have hA : maskA (x%729) = maskA x := by rw [← maskA_mod (x%729),h3,maskA_mod]
  have hB : maskB (x%729) = maskB x := by rw [← maskB_mod (x%729),h3,maskB_mod]
  have hW : maskWN (x%729) = maskWN x := by rw [← maskWN_mod (x%729),h3,maskWN_mod]
  have hr := (h x hx).2.2
  simp only [table,hW,hA,hB,zero_add] at hr
  have v := Nat.mul_le_mul_left (L * maskWN x) hr
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc _ _ (P (2*x)),
    ← Nat.mul_assoc _ _ (P ((2*x-1)/3))] at v
  exact le_trans (Nat.add_le_add
    (Nat.add_le_add (ceil_mul hu _) (Nat.mul_le_mul_right _ (ceil_mul hu _)))
    (Nat.mul_le_mul_right _ (ceil_mul hu _))) v

noncomputable section

private theorem tilt_real {a b R A B W s z p : ℕ} (hb : 0 < b)
    (h : b*1000000000*A*s+a*1000000000*B*z ≤ (b*W)*(R*p)) :
    (A:ℝ)*s + (B:ℝ)*(((a:ℝ)/b)*z) ≤ ((R:ℝ)/1000000000)*p*W := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hh : (b:ℝ)*1000000000*A*s+(a:ℝ)*1000000000*B*z ≤ (b*(W:ℝ))*(R*(p:ℝ)) :=
    by exact_mod_cast h
  field_simp
  linarith only [hh]

theorem tilt_bound {P : ℕ → ℕ} {a b R U : ℕ} (hb : 0 < b)
    (h : Fits P (table b 0 (b*1000000000) (a*1000000000) R) U)
    (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun w => ((a:ℝ)/b)^rank w) ≤
      ((R:ℝ)/1000000000)^t * ((U:ℝ)/1000000000) := by
  have hl (y : ℕ) (hy : y%3 ≠ 0) : (1000000000:ℝ) ≤ P y := by
    exact_mod_cast (h y hy).1
  have hstep (y : ℕ) (hy : y%3 ≠ 0) :
      maskLaw y false * P (2*y) + maskLaw y true * (((a:ℝ)/b)*P (move y true)) ≤
      (R:ℝ)/1000000000 * (P y:ℝ) := by
    rw [maskLaw_expect_le y hy,maskA_mod,maskB_mod]
    have hu := unpack hb h y hy
    rw [zero_mul,zero_add] at hu
    exact tilt_real hb hu
  have hm := mean_rank_le maskFair ((a:ℝ)/b) (fun y => (P y:ℝ)) 1000000000
    ((R:ℝ)/1000000000) (by positivity) (by norm_num) (by positivity) hl hstep x t hx
  have hu : (P x:ℝ) ≤ U := by exact_mod_cast (h x hx).2.1
  rw [mul_div_assoc] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hu (by positivity)) (by positivity))

#print axioms tilt_bound
end
end CollatzLocal.TritCube.Path.Fan.Tide.RankCert
end
