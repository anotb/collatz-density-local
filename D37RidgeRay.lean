module
public import D37RidgePlan20
public import D37OriginTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open PhysicalProof

namespace Ridge

/-! The .945 kernel uses the original .95 threshold distribution. The
dyadic phases are repriced in the new exponent at cost at most 1.14. -/

def base := Ray.gridScale * Ray.G 1
def stripRate := base * (d c₀-1) * 1.14

theorem base_low : 3.1692*10.2 ≤ base :=
  mul_le_mul (le_trans (by norm_num) first_factor) Ray.G_bounds.1
    (by norm_num) (by unfold Ray.gridScale;positivity)

theorem base_nn : 0 ≤ base := le_trans (by norm_num) base_low

theorem strip_nn : 0 ≤ stripRate := mul_nonneg
  (mul_nonneg base_nn (by linarith only [d₀_bounds.1])) (by norm_num)

theorem table_scale : ((3:ℝ)^c)^21 ≤ 1.123*Ray.gridScale := by
  have ht : (3:ℝ)^(21*(c-c₀)) ≤ 1.123 := by
    apply power_top 21 200 <;> norm_num [c,c₀]
  have he : ((3:ℝ)^(c-c₀))^21 ≤ 1.123 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),mul_comm]
    exact ht
  rw [show c=c-c₀+c₀ by ring,Real.rpow_add (by norm_num : (0:ℝ)<3),mul_pow]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem scaled (j : ℕ) :
    ((3:ℝ)^c)^(depth j) ≤ 1.123*Ray.gridScale*e (1.585*c*(j+1:ℕ)) :=
  (strip_scale (by norm_num [c] : 0 ≤ c) j).trans
    (mul_le_mul_of_nonneg_right table_scale (e_pos _).le)

theorem dyadic {T : Finset ℝ} (a : Ray.Phase T 2) (g : Ray.Grid T) :
    a.layer g c ≤ 1.01*Ray.unitCharge := by
  rw [← a.dyadic g,Ray.Phase.layer,Ray.Phase.layer,mul_sum]
  apply sum_le_sum
  intro i hi
  have ht : (i:ℝ) ≤ 2 := by exact_mod_cast (show i ≤ 2 from Nat.le_of_lt_succ (mem_range.mp hi))
  have h₀ : 1 ≤ a.s+2*i := by linarith only [a.lo,Nat.cast_nonneg (α:=ℝ) i]
  have h₁ : a.s+2*i ≤ 7 := by linarith only [a.hi,ht]
  have h₂ : (a.s+2*i)^(c-c₀) ≤ 1.01 := by
    refine le_trans (Real.rpow_le_rpow (zero_le_one.trans h₀) h₁
      (by norm_num [c,c₀] : 0 ≤ c-c₀)) ?_
    apply power_top 1 200 <;> norm_num [c,c₀]
  have hd : 0 ≤ g.cdf (a.s+2*i)-g.cdf ((a.s+2*i)/2) :=
    sub_nonneg.mpr (g.cdf_mono (by linarith only [h₀]))
  unfold Ray.strip
  rw [Nat.cast_ofNat,show c-1=c-c₀+(c₀-1) by ring,
    Real.rpow_add (zero_lt_one.trans_le h₀),mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (Ray.r_pos (zero_lt_one.trans_le h₀)).le hd)

theorem dyadic_rate :
    1.01*Ray.unitCharge ≤ (1-e (c-1))*(1.015*(Ray.G 1*(d c₀-1))) := by
  have hp : 0 ≤ Ray.G 1 := by linarith only [Ray.G_bounds.1]
  have hd : 0 ≤ d c₀-1 := by linarith only [d₀_bounds.1]
  have ht : e c ≤ 1.039 := by unfold e c;apply power_top 11 200 <;> norm_num
  have he : e (c-1) ≤ 0.5195 := by
    rw [e,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
    change e c/2 ≤ _
    linarith only [ht]
  have h₀ : 1.01*(e c₀-1) ≤ (1-e (c-1))*1.015*(d c₀-1) := by
    linarith only [first_bounds.2.1,d₀_bounds.1,
      mul_nonneg (sub_nonneg.mpr he) hd]
  unfold Ray.unitCharge
  linarith only [mul_le_mul_of_nonneg_left h₀ hp]

theorem phase_mass {T : Finset ℝ} (g : Ray.Grid T)
    (a : ℕ → Ray.Phase T 2) (n : ℕ) :
    g.law.avg (Ray.mass g a c n) ≤ 1.015*(Ray.G 1*(d c₀-1)) := by
  let u := 1.015*(Ray.G 1*(d c₀-1))
  have hu : 0 ≤ u := mul_nonneg (by norm_num)
    (mul_nonneg (by linarith only [Ray.G_bounds.1]) (by linarith only [d₀_bounds.1]))
  have hr : 0 ≤ e (c-1) := (e_pos _).le
  have h (k : ℕ) : (∑ i ∈ range k, e (c-1)^i * ((1-e (c-1))*u)) +
      e (c-1)^k*u = u := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ];linarith only [ih]
  unfold Ray.mass
  rw [Ray.avg_sum]
  refine le_trans ?_ (le_trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hr n) hu))
    (h n).le)
  apply sum_le_sum
  intro j _
  rw [Ray.avg_mul,Ray.Phase.expected]
  exact mul_le_mul_of_nonneg_left ((dyadic (a j) g).trans dyadic_rate) (pow_nonneg hr _)

theorem cover (g : Grid) {j : ℕ} (hj : j<8980) {V : ℕ → ℝ} (hv : ∀ x, 0 ≤ V x) :
    g.law.avg (fun i => ∑ x ∈ range roof,
      V (x%3^(depth j))*Ray.stripAt (depth j) 14233 x c (g.cut i)) ≤
      stripRate * e (1.585*c*(j+1:ℕ)) * Ray.normalizedMean (depth j) V := by
  have h := (Ray.actualCover g (depth_lt hj) (by decide)
    (by decide : 14233 ≤ 14234) hv roof c).bound (fun a => phase_mass g a _)
  have hμ : 0 ≤ Ray.normalizedMean (depth j) V :=
    sum_nonneg fun _ _ => div_nonneg (hv _) (by positivity)
  have hp : 0 ≤ Ray.G 1 := by linarith only [Ray.G_bounds.1]
  have hd : 0 ≤ d c₀-1 := by linarith only [d₀_bounds.1]
  have he := e_pos (1.585*c*(j+1:ℕ))
  have hs : 0 ≤ Ray.gridScale := by unfold Ray.gridScale;positivity
  refine (h.trans (mul_le_mul_of_nonneg_right (scaled j) (by positivity))).trans ?_
  unfold stripRate base
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs hp) hd) he.le) hμ]

/-- Negative mass in the original exponent, before the small correction. -/
def correction (θ : ℝ) (x : ℕ) : ℝ :=
  if Odd x then Ray.block c₀ (Ray.D 21 0) 3 θ x else 0

def rawStart (V : ℕ → ℝ) (θ : ℝ) (x : ℕ) :=
  1.128*(V (x%3^21)*Ray.signedAt 21 x θ)-0.007*(V (x%3^21)*correction θ x)

def start (V : ℕ → ℝ) (θ : ℝ) (x : ℕ) :=
  if x<2^144 then rawStart V θ x else 0

def openingGain (μ : ℝ) :=
  μ*base*(1.128*(d c₀-1)-1.135*((3:ℝ)^c₀-1))-1.128*shift₀

theorem correction_nn {θ : ℝ} (ht : 1≤θ) (x : ℕ) : 0 ≤ correction θ x := by
  unfold correction
  split
  · exact Ray.block_pos (by decide) (zero_le_one.trans ht)
  · exact le_rfl

theorem correction_bound (g : Grid) (V : ℕ → ℝ) :
    g.law.avg (fun i => ∑ x ∈ range (2^144), V (x%3^21)*correction (g.cut i) x) ≤
      Ray.normalizedMean 21 V * base * ((3:ℝ)^c₀-1) := by
  let phase (a : ℕ) := Ray.select (by decide : 21 < 9002)
    (by decide : 0 < 14234) (k:=3) (Or.inr rfl) a 0
  let f (a i : ℕ) := V a * (Ray.gridScale/(3:ℝ)^21 * (phase a).realized g c₀ i)
  refine le_trans (g.law.mono (g:=fun i => ∑ a ∈ range (3^21), f a i) ?_) ?_
  · intro i hi
    unfold correction
    rw [← Ray.collect_neg]
    apply sum_le_sum
    intro a ha
    exact le_of_eq (congrArg (V a * ·) (Ray.negative_eq g hi (by decide) (by decide)
      (mem_range.mp ha) c₀ (by decide)))
  · rw [Ray.avg_sum,Ray.normalizedMean,sum_mul,sum_mul]
    apply sum_le_sum
    intro a _
    unfold f
    rw [Ray.avg_mul,Ray.avg_mul,Ray.Phase.expected,Ray.Phase.triadic]
    unfold base
    exact le_of_eq (by ring)

theorem start_bound (g : Grid) (V : ℕ → ℝ) (hv : ∀ x, 0 ≤ V x) (hu : ∀ x, V x≤1) :
    openingGain (Ray.normalizedMean 21 V) ≤
      g.law.avg (fun i => ∑ x ∈ range roof, start V (g.cut i) x) := by
  have hf (i : ℕ) : (∑ x ∈ range roof, start V (g.cut i) x) =
      1.128*Ray.lowSigned (2^144) V (g.cut i) -
        0.007*∑ x ∈ range (2^144), V (x%3^21)*correction (g.cut i) x := by
    rw [← sum_subset (f:=start V (g.cut i))
      (range_mono (show 2^144 ≤ roof from Nat.pow_le_pow_right (by decide)
        (by decide : 144≤14274))) (fun x _ hx => ite_eq_right (fun h => hx (mem_range.mpr h)))]
    rw [Ray.lowSigned,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun x hx => ite_eq_left (mem_range.mp hx)
  simp only [hf]
  rw [Ray.avg_sub,Ray.avg_mul,Ray.avg_mul]
  have hs := Ray.actual_opening g (by decide) (by decide) hv hu
  rw [initialSignal,g.marker,show 2*c₀=1/10 by norm_num [c₀]] at hs
  have hc := correction_bound g V
  refine le_trans (le_of_eq ?_) (sub_le_sub
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤1.128))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤0.007)))
  unfold openingGain base Ray.gridScale
  ring

#print axioms cover
#print axioms start_bound
end Ridge

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
