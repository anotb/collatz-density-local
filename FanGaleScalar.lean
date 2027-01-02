module
public import FanGaleScalarTilt
public import FanTideBox
import all FanTideLiftCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The mask price is charged to the binary deficit and the expected
stake of the intermediate observation. Only the first moment is approximated. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
open Finset Forecast
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {A : Finset ℕ} {J R i j : ℕ} {L : ℝ}

private theorem stake_bound {a b c d e h fee : ℝ} {M : View → ℝ}
    (hA : A.Nonempty) (r : ℕ → ℕ)
    (hx : ∀ x ∈ A, x%3 ≠ 0) (hb : ∀ x ∈ A, Box j x a b c d e) (hc : c ≤ 0)
    (hs : Scalar.Holds ((a-b+c)/2) ((d-e-c^2)/6) ((d+e)/6) ((a+b)/2) h L fee)
    (hl : 0 < L) (hM : ∀ v, |M v| ≤ (a+b)/2) {τ : ℝ} (ht : 0 ≤ τ)
    (hm : ∀ x ∈ A, |moment 1 j x - (a-b)/2 -
      mean maskLaw x J (fun w => M (view R (x,w)))| ≤ τ) :
    charge A r i j ≤ h * bits A r i + fee + τ +
      L * joint maskLaw A J (fun a => stake A r i L (M (view R a)) a.1) := by
  let s := fun x => Read.signedBias A r x i
  let z := fun x => bias A r i (r x%2^i)
  let m := fun x => mean maskLaw x J (fun w => M (view R (x,w)))
  let u := fun x => (a-b)/2*s x + c/2*(z x)^2 + (d-e)/6*(s x)^3 -
    c^2/6*(z x)^4 + (d+e)/6*|z x|^3
  let p := fun x => (a-b+c)/2*(z x)^2 + (d-e-c^2)/6*(z x)^4 + (d+e)/6*|z x|^3
  let v := fun x => mean maskLaw x J (fun w => stake A r i L (M (view R (x,w))) x)
  have hp : charge A r i j ≤ avg A (fun x => u x + s x*m x + τ) := by
    apply avg_mono
    intro x hx'
    have hab : |s x| = |z x| := sign_abs A r x i
    have h2 : (s x)^2 = (z x)^2 := by rw [← sq_abs,hab,sq_abs]
    have h4 : (s x)^4 = (z x)^4 := by
      rw [← Even.pow_abs (by decide : Even 4),hab,Even.pow_abs (by decide : Even 4)]
    have h0 := price_box (s:=s x) (hx x hx') (hb x hx') hc
      (Read.signedBias_abs A r x i) ht (hm x hx')
    rw [h2,h4,hab] at h0
    exact h0
  have heq : avg A u = avg A p := by
    simp only [u,p,s,z,avg_add,avg_sub,avg_mul,avg_signed_sq,avg_signed_cube]
    ring
  have hsum : avg A (fun x => p x + s x*m x) ≤
      avg A (fun x => h*entropyBit (z x) + fee + L*v x) :=
    avg_mono fun x _ => tilt_mean A r R J i x hs hl hM
  rw [avg_add,avg_const hA,avg_add,heq] at hp
  simp only [avg_add,avg_mul,avg_const hA] at hsum
  change charge A r i j ≤ h * avg A (fun x => entropyBit (z x)) + fee + τ + L * avg A v
  linarith only [hp,hsum]

theorem charge_stake {fee h : ℝ} {M : View → ℝ}
    (hA : A.Nonempty) (r : ℕ → ℕ)
    (hx : ∀ x ∈ A, x%3 ≠ 0)
    (hb : ∀ x ∈ A, Box j x (141/1000) (-6011/50000) (-12753/100000) (2251/100000) (-159/12500))
    (hs : Scalar.Holds (13369/200000) (189660991/60000000000)
      (979/600000) (1039/100000) h L fee)
    (hl : 0 < L) (hM : ∀ v, |M v| ≤ 1039/100000)
    {τ : ℝ} (ht : 0 ≤ τ)
    (hm : ∀ x ∈ A, |moment 1 j x - (65305/500000) -
      mean maskLaw x J (fun w => M (view R (x,w)))| ≤ τ) :
    charge A r i j ≤ h * bits A r i + fee + τ +
      L * joint maskLaw A J (fun a => stake A r i L (M (view R a)) a.1) := by
  refine stake_bound hA r hx hb (by norm_num) ?_ hl ?_ ht ?_
  · convert hs using 1 <;> norm_num
  · rw [show ((141:ℝ)/1000 + -6011/50000)/2 = 1039/100000 by norm_num]
    exact hM
  · rw [show ((141:ℝ)/1000 - -6011/50000)/2 = 65305/500000 by norm_num]
    exact hm

#print axioms charge_stake
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end
