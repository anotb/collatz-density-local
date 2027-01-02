module
public import FanTwinViewPair
public import FanTwinView
public import FanTwinPrice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Approximate the joint error, preserving its local scale for each binary prefix. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

variable {A : Finset ℕ} {i j x J : ℕ}
local notation "δ" => (1039/100000:ℝ)
local notation "ε" => (733/100000:ℝ)

theorem signal_bound {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (y v : ℝ) (d : Bool)
    (k : ℕ) (hw : Warm) (h : Valid) (hj : 71 ≤ j) (hx : x%3 ≠ 0) :
    |signal a y (sg d*v) j k x| ≤ Local.rad a y v := by
  let s := pair diagonal false j x - 7315/100000
  let t := pair side true j x
  have h0 : |moment 1 j x - 13061/100000| ≤ δ := by
    have u := hw j x hj hx
    exact abs_le.mpr ⟨by linarith only [u.nfirst],by linarith only [u.first]⟩
  have h1 : |y*s - sg d*v*((-1:ℝ)^k*t)| ≤ ε * max |y| |v| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,sg_unit,one_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have hm : 0 ≤ max |y| |v| := (abs_nonneg y).trans (le_max_left _ _)
    have he : |s| + |t| ≤ ε := (h j x hj hx).linear
    linarith only [mul_le_mul_of_nonneg_left he hm,
      mul_le_mul_of_nonneg_right (le_max_left |y| |v|) (abs_nonneg s),
      mul_le_mul_of_nonneg_right (le_max_right |y| |v|) (abs_nonneg t)]

  unfold signal Local.rad
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith only [mul_le_mul_of_nonneg_left h0
      (mul_nonneg (sub_nonneg.mpr hb) (abs_nonneg y))]
  · rw [abs_mul,abs_of_nonneg ha,mul_assoc a ε]
    exact mul_le_mul_of_nonneg_left h1 ha

private theorem mean_minus (x t : ℕ) (f g : List Bool → ℝ) :
    mean maskLaw x t (fun w => f w - g w) = mean maskLaw x t f - mean maskLaw x t g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem signal_split (hj : 71 ≤ j) (y v a : ℝ) (x : ℕ) :
    signal a y v j 0 x =
      mean maskLaw x (j-71) (fun w => signal a y v 71 (rank w) (walk x w)) := by
  rw [signal,moment_split hj,pair_split hj,pair_split hj]
  simp only [signal,
    Bool.false_eq_true,↓reduceIte,one_mul,pow_zero]
  simp only [expected_add,expected_mul,mean_minus,expected_const maskFair]

private theorem digit_mod (n i : ℕ) : digit (n % 2^(i+1)) i = digit n i := by
  rw [digit_step]
  have he : (n % 2^i + 2^i * bit (digit n i)) / 2^i = bit (digit n i) := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),Nat.zero_add]
  rw [digit,he]
  cases digit n i <;> rfl

theorem access (r : ℕ → ℕ) (i R : ℕ) (hj : J+71 ≤ j) (ht : 75 ≤ j)
    (hw : Warm) (h : Valid) :
    ∃ M : ℕ → Gale.View → ℝ, (∀ x v, |M (r x % 2^(i+1)) v| ≤ radius A r i x) ∧
      ∀ x, x%3 ≠ 0 → |residual A r i j x -
      mean maskLaw x J (fun w => M (r x % 2^(i+1)) (Gale.view R (x,w)))| ≤ δ * groupTail R j := by
  let y := bias A r (i+1)
  let m (p : ℕ) := Local.coeff (bias A r i (p%2^i)) (digit p i)
  let v (p : ℕ) := y (p%2^i + bit (!(digit p i))*2^i)
  let F (p : ℕ) := signal (m p) (y p) (sg (digit p i)*v p) 71
  let D (p : ℕ) := Local.rad (m p) (y p) (v p)
  have B (p k x : ℕ) (hx : x%3≠0) : |F p k x| ≤ D p := by
    obtain ⟨h1,h2⟩ : 0 ≤ m p ∧ m p ≤ 4/5 := by
      obtain ⟨hl,hu⟩ := bias_bounds A r i (p%2^i)
      unfold m Local.coeff
      cases digit p i <;> norm_num [sg] <;> constructor <;> linarith only [hl,hu]
    exact signal_bound h1 (by linarith) _ _ _ _ hw h (by decide) hx
  have C (p k x y : ℕ) (hx : x%3≠0) (hy : y%3≠0) (he : x ≡ y [MOD 3^79]) :
      F p k x = F p k y := by
    unfold F signal
    rw [diagonal_low _ hx hy he,side_low _ hx hy he,moment_low79 hx hy he]

  obtain ⟨M,hm,he⟩ := view_variable hj ht R F B C
  have mb (x : ℕ) : m (r x % 2^(i+1)) = mult A r i x := by
    simp only [m,digit_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ i))]
    rfl
  have vb (x : ℕ) : v (r x % 2^(i+1)) = peer A r i x := by
    simp only [v,digit_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ i))]
    rfl
  have db (x : ℕ) : D (r x % 2^(i+1)) = radius A r i x := by
    unfold D
    rw [mb,vb]
    rfl
  refine ⟨M,fun x w => (hm _ w).trans_eq (db x),?_⟩
  intro x hx
  have h0 := he (r x % 2^(i+1)) x hx
  rw [db] at h0
  simp only [F,mb,digit_mod,vb] at h0
  rw [residual,signal_split (by omega : 71 ≤ j)]
  exact h0.trans (mul_le_mul_of_nonneg_right (radius_le A r i x) (groupTail_nonneg _ _))

end Twin

end Tide
#print axioms Tide.Twin.access
#print axioms Tide.Twin.signal_bound
end CollatzLocal.TritCube.Path.Fan
end
end
