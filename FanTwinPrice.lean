module
public import FanTwinRebate
public import FanTwinFold
import all FanTideLiftCharge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Separate the original mask approximation from the credit for the next digit. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

variable {A : Finset ℕ} {i j : ℕ}
private theorem linearize (r : ℕ → ℕ) {a b c d e : ℝ}
    (hx : ∀ x ∈ A, x%3≠0) (hb : ∀ x ∈ A, Box j x a b c d e) (hc : c ≤ 0) :
    charge A r i j ≤ avg A (fun x =>
      (a-b+c)/2*(z A r i x)^2 + (d-e-c^2)/6*(z A r i x)^4 + (d+e)/6*|z A r i x|^3 +
       Read.signedBias A r x i * (moment 1 j x - (a-b)/2)) := by
  let s := fun x => Read.signedBias A r x i
  let z := fun x => bias A r i (r x%2^i)
  let m := fun x => moment 1 j x - (a-b)/2
  let u := fun x => (a-b)/2*s x + c/2*(z x)^2 + (d-e)/6*(s x)^3 -
    c^2/6*(z x)^4 + (d+e)/6*|z x|^3
  let p := fun x => (a-b+c)/2*(z x)^2 + (d-e-c^2)/6*(z x)^4 + (d+e)/6*|z x|^3

  have hp : charge A r i j ≤ avg A (fun x => u x + s x*m x) := by
    apply avg_mono
    intro x hx'
    have hab : |s x| = |z x| := sign_abs A r x i
    have h2 : (s x)^2 = (z x)^2 := by rw [← sq_abs,hab,sq_abs]
    have h4 : (s x)^4 = (z x)^4 := by
      rw [← Even.pow_abs (by decide : Even 4),hab,Even.pow_abs (by decide : Even 4)]
    have h0 := price_box (s:=s x) (hx x hx') (hb x hx') hc
      (Read.signedBias_abs A r x i) (τ:=0) (m:=m x) le_rfl (by simp only [m,sub_self,abs_zero,le_refl])
    rw [h2,h4,hab,add_zero] at h0
    exact h0
  have heq : avg A u = avg A p := by
    simp only [u,p,s,z,avg_add,avg_sub,avg_mul,avg_signed_sq,avg_signed_cube]
    ring

  rw [avg_add,heq,←avg_add] at hp
  exact hp

def Warm := ∀ j x : ℕ, 71 ≤ j → x%3 ≠ 0 →
    Box j x (141/1000) (-6011/50000) (-12753/100000) (2251/100000) (-159/12500)

def signal (a y w : ℝ) (j k x : ℕ) : ℝ :=
  (1-a)*y*(moment 1 j x - 13061/100000) +
  a*(y*(pair diagonal false j x - 7315/100000) - w*((-1:ℝ)^k * pair side true j x))

def residual (A : Finset ℕ) (r : ℕ → ℕ) (i j x : ℕ) :=
  signal (mult A r i x) (z A r (i+1) x) (sg (digit (r x) i)*peer A r i x) j 0 x

def drift (A : Finset ℕ) (r : ℕ → ℕ) (i x : ℕ) : ℝ :=
  (14/3000) * |z A r i x| ^ 3

def mainPoly (v : ℝ) :=
  10569/200000 * v^2 + 189660991/60000000000 * v^4 + 9379/600000 * |v|^3

theorem charge_adjacent (r : ℕ → ℕ) (hx : ∀ x ∈ A, x%3≠0) (hw : Warm)
    (h : Valid) (hj : 71 ≤ j) :
    paid A r (i+1) j ≤ avg A (fun x =>
      mainPoly (z A r (i+1) x) + sg (digit (r x) (i+1)) * residual A r i j x)
      + (avg A (drift A r i) - avg A (drift A r (i+1))) := by

  have hb := linearize (i:=i+1) r hx (fun x he => hw j x hj (hx x he)) (by norm_num)
  let u := fun x => mainPoly (z A r (i+1) x) + sg (digit (r x) (i+1)) * residual A r i j x
  let T := fun x => Local.target (z A r i x) (z A r (i+1) x)
  have hp : charge A r (i+1) j ≤ avg A (fun x =>
      u x + T x + drift A r i x - drift A r (i+1) x +
      rebate A r i j x - credit A r i x) := by
    refine hb.trans (avg_mono fun x he => ?_)
    have h0 := rebate_le A r i j x (hx x he) (h _ _ hj (hx x he))
    simp only [u,T,Local.target,mainPoly,residual,signal,pow_zero,one_mul,
      drift,credit,Local.gain,Read.signedBias,z] at h0 ⊢
    linarith only [h0]
  rw [avg_sub,avg_add,avg_sub,avg_add,avg_add] at hp
  have hc : avg A T ≤ avg A (credit A r i) := credit_avg A r i
  rw [paid,cut,ite_eq_right (show ¬(i+1=0 ∨ j<71) by omega),Nat.add_sub_cancel]
  change charge _ _ _ _ - _ ≤ avg A u + _
  linarith only [hp,hc]


theorem charge_zero (hA : A.Nonempty) (r : ℕ → ℕ) (hx : ∀ x ∈ A, x%3≠0)
    (hw : Warm) (hj : 71 ≤ j) : paid A r 0 j ≤ 9/100 := by
  rw [paid,cut,ite_eq_left (Or.inl rfl),sub_zero]
  have hb := linearize (i:=0) r hx (fun x he => hw j x hj (hx x he)) (by norm_num)
  refine hb.trans ((avg_mono (g:=fun _ => 9/100) ?_).trans_eq (avg_const hA _))
  intro x h
  have hy : |z A r 0 x| ≤ 1 := abs_le.mpr (bias_bounds _ _ _ _)
  have hy2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hy3 := pow_le_pow_left₀ (abs_nonneg _) hy 3
  have hy4 := pow_le_pow_left₀ (abs_nonneg _) hy 4
  rw [sq_abs] at hy2
  rw [Even.pow_abs (by decide : Even 4)] at hy4
  have he : |moment 1 j x - (141/1000 - -6011/50000)/2| ≤ 1039/100000 := by
    have hh := hw j x hj (hx _ h)
    exact abs_le.mpr ⟨by linarith only [hh.nfirst],by linarith only [hh.first]⟩
  have hc := mul_le_mul (Read.signedBias_abs A r x 0) he (abs_nonneg _) zero_le_one
  rw [← abs_mul] at hc
  linarith only [hy2,hy3,hy4,(abs_le.mp hc).2]

end Twin

end Tide
#print axioms Tide.Twin.charge_adjacent
end CollatzLocal.TritCube.Path.Fan
end
end
