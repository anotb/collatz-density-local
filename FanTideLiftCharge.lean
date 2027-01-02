module
public import FanTideLift
public import FanTideTaylor
public import FanTideBox
public import FanTideScalarBase
import FanGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic charge from the binary and joint observations

Project the odd powers of the signed prediction before applying the scalar
inequality. The error of the first-moment approximation is paid only once.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Finset Forecast
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/- Only the elementary finite-average identities from FanAverage are needed.
   Keeping them local avoids importing the separate 304-table calculation. -/
section
variable {A : Finset ℕ} {f g : ℕ → ℝ}
private theorem avg_mono (h : ∀ x ∈ A, f x ≤ g x) : avg A f ≤ avg A g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private theorem avg_const (ha : A.Nonempty) (c : ℝ) : avg A (fun _ => c) = c := by
  have hc : (A.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ha).ne'
  rw [avg,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hc]

private theorem avg_add (A : Finset ℕ) (f g : ℕ → ℝ) :
    avg A (fun x => f x+g x) = avg A f + avg A g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

private theorem avg_sub (A : Finset ℕ) (f g : ℕ → ℝ) :
    avg A (fun x => f x-g x) = avg A f - avg A g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

private theorem avg_mul (A : Finset ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg A (fun x => c * f x) = c * avg A f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

end


variable {A : Finset ℕ} {i j x : ℕ} {a b c d e h l fee τ : ℝ}

/-- Conditional expectation of the digit sign turns the cubic into a quartic. -/
theorem avg_signed_cube (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) :
    avg A (fun x => (Read.signedBias A r x i)^3) =
    avg A (fun x => (bias A r i (r x%2^i))^4) := by
  let f (p : ℕ) (u : Bool) := (Look.sg u * bias A r i p)^3
  refine (Look.avg_digit A r i f).trans ?_
  apply congrArg (avg A)
  funext y
  simp only [f,Look.expBit,Look.probBit,Look.sg,Bool.false_eq_true,ite_false,ite_true]
  ring

private theorem sign_abs (A : Finset ℕ) (r : ℕ → ℕ) (x i : ℕ) :
    |Read.signedBias A r x i| = |bias A r i (r x%2^i)| := by
  rw [Read.signedBias,abs_mul,
    show |Look.sg (digit (r x) i)| = 1 by cases digit (r x) i <;> norm_num [Look.sg],
    one_mul]

private theorem cubic {s : ℝ} (hb : Box j x a b c d e) :
    moment 3 j x * s^3 ≤ (d-e)/2 * s^3 + (d+e)/2 * |s|^3 := by
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]
    linarith only [mul_le_mul_of_nonneg_right hb.third (pow_nonneg hs 3)]
  · rw [abs_of_nonpos hs]
    linarith only [mul_le_mul_of_nonneg_right hb.nthird (pow_nonneg (neg_nonneg.mpr hs) 3)]

private theorem price_box {s m : ℝ} (hx : x%3 ≠ 0) (hb : Box j x a b c d e)
    (hc : c ≤ 0) (hs : |s| ≤ 1) (ht : 0 ≤ τ)
    (hm : |moment 1 j x - (a-b)/2 - m| ≤ τ) :
    price s j x ≤ (a-b)/2*s + c/2*s^2 + (d-e)/6*s^3 - c^2/6*s^4 +
      (d+e)/6*|s|^3 + s*m + τ := by
  have h1 : (moment 1 j x - (a-b)/2 - m)*s ≤ τ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    simpa using mul_le_mul hm hs (abs_nonneg _) ht
  have h2 := mul_le_mul_of_nonneg_right hb.nsecond (sq_nonneg s)
  have h3 := cubic (s:=s) hb
  have h4 : c^2 ≤ (moment 2 j x)^2 := by
    have ht0 : -c ≤ moment 2 j x := by linarith only [hb.nsecond]
    have hh := pow_le_pow_left₀ (neg_nonneg.mpr hc) ht0 2
    simpa only [neg_sq] using hh
  have h4' := mul_le_mul_of_nonneg_right h4 (show 0 ≤ s^4 by positivity)
  linarith only [price_taylor hs j x hx,h1,h2,h3,h4']

private theorem project_charge (hA : A.Nonempty) (r : ℕ → ℕ)
    (hx : ∀ x ∈ A, x%3 ≠ 0) (hb : ∀ x ∈ A, Box j x a b c d e) (hc : c ≤ 0)
    (hs : Scalar.Holds ((a-b+c)/2) ((d-e-c^2)/6) ((d+e)/6) ((a+b)/2) h l fee)
    (m v : ℕ → ℝ) (ht : 0 ≤ τ)
    (hm : ∀ x ∈ A, |moment 1 j x - (a-b)/2 - m x| ≤ τ)
    (hv : ∀ x ∈ A, |v x| ≤ 1)
    (hp : avg A (fun x => Read.signedBias A r x i * m x) ≤
      avg A (fun x => (a+b)/2 * |bias A r i (r x%2^i)| * |v x|)) :
    charge A r i j ≤ h * bits A r i + l * avg A (fun x => entropyBit (v x)) + fee + τ := by
  let s := fun x => Read.signedBias A r x i
  let z := fun x => bias A r i (r x%2^i)
  let u := fun x => (a-b)/2*s x + c/2*(z x)^2 + (d-e)/6*(s x)^3 -
    c^2/6*(z x)^4 + (d+e)/6*|z x|^3
  let w := fun x => (a-b+c)/2*(z x)^2 + (d-e-c^2)/6*(z x)^4 + (d+e)/6*|z x|^3
  let q := fun x => (a+b)/2 * |z x| * |v x|
  have hand : charge A r i j ≤ avg A (fun x => u x + s x*m x + τ) := by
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
  have heq : avg A u = avg A w := by
    simp only [u,w,s,z,avg_add,avg_sub,avg_mul,avg_signed_sq,avg_signed_cube]
    ring
  have htotal : avg A w + avg A q ≤ h * bits A r i + l * avg A (fun x => entropyBit (v x)) + fee := by
    rw [← avg_add]
    have term : avg A (fun x => w x + q x) ≤
        avg A (fun x => h * entropyBit (z x) + l * entropyBit (v x) + fee) :=
      avg_mono fun x hx' => hs (z x) (v x) (abs_le.mpr (bias_bounds _ _ _ _)) (hv x hx')
    simpa only [avg_add,avg_mul,avg_const hA,bits,z] using term
  rw [avg_add,avg_const hA,avg_add,heq] at hand
  have hq : avg A (fun x => s x*m x) ≤ avg A q := hp
  linarith only [hand,htotal,hq]

/-- Charge when the first moment is observed through a fixed trit class. -/
theorem charge_le {R : ℕ} (hA : A.Nonempty) (r : ℕ → ℕ)
    (hx : ∀ x ∈ A, x%3 ≠ 0) (hb : ∀ x ∈ A, Box j x a b c d e) (hc : c ≤ 0)
    (hs : Scalar.Holds ((a-b+c)/2) ((d-e-c^2)/6) ((d+e)/6) ((a+b)/2) h l fee)
    (M : ℕ → ℝ) (ht : 0 ≤ τ)
    (hm : ∀ x ∈ A, |M (x%3^R)| ≤ (a+b)/2 ∧
      |moment 1 j x - (a-b)/2 - M (x%3^R)| ≤ τ) :
    charge A r i j ≤ h * bits A r i + l * observedBits A r R i + fee + τ := by
  rw [← avg_entropy_observed]
  exact project_charge hA r hx hb hc hs (fun x => M (x%3^R))
    (fun x => bias (tritClass A R (x%3^R)) r i (r x%2^i)) ht
    (fun x hx' => (hm x hx').2) (fun _ _ => abs_le.mpr (bias_bounds _ _ _ _))
    (avg_signed_mul_le A r R i M (fun x hx' => (hm x hx').1))

/-- The unobserved version pays only the original bit entropy. -/
theorem charge_plain (hA : A.Nonempty) (r : ℕ → ℕ)
    (hx : ∀ x ∈ A, x%3 ≠ 0) (hb : ∀ x ∈ A, Box j x a b c d e) (hc : c ≤ 0)
    (hs : Scalar.Holds ((a-b+c)/2) ((d-e-c^2)/6) ((d+e)/6) ((a+b)/2) h 0 fee) :
    charge A r i j ≤ h * bits A r i + fee := by
  let m := fun x => moment 1 j x - (a-b)/2
  have hm (x : ℕ) (hx' : x ∈ A) : |m x| ≤ (a+b)/2 := by
    unfold m
    exact abs_le.mpr ⟨by linarith only [(hb x hx').nfirst],by linarith only [(hb x hx').first]⟩
  have hp : avg A (fun x => Read.signedBias A r x i * m x) ≤
      avg A (fun x => (a+b)/2 * |bias A r i (r x%2^i)| * |(1:ℝ)|) := by
    apply avg_mono
    intro x hx'
    refine (le_abs_self _).trans ?_
    rw [abs_mul,sign_abs,abs_one,mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_right (hm x hx') (abs_nonneg _)
  have he := project_charge (i:=i) hA r hx hb hc hs m (fun _ => 1)
    (le_refl 0) (fun _ _ => by simp [m]) (fun _ _ => by simp) hp
  simpa only [zero_mul,add_zero] using he

#print axioms avg_signed_cube
#print axioms charge_le
#print axioms charge_plain
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
