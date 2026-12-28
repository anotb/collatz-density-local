module
public import D37SlidePrice
public import D37SlideEnds
public import Level.Five.KrawMoment

/-! A short clock cannot reach the target count with enough probability
to violate the primitive profile. Use the tilted binomial law at 3/2. -/
@[expose] public section
namespace CollatzLocal.Narrow.Slide
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open DensityRoute.Port.Seed.Fluctuation DensityRoute.Port.Seed.Fluctuation.Hulls
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000
set_option exponentiation.threshold 6000

def span (d : ℕ) := 317*d/200 + 16

theorem span_max : ∀ d < 177, (3:ℕ)^d < 2^(317*d/200+1) := by decide +kernel

theorem span_ok {u d : ℕ} (hd : d ≤ 176) (hv : (2:ℤ)^(u+1) ≤ 3^d) : u+17 ≤ span d := by
  have ht : (2:ℕ)^(u+1) < 2^(317*d/200+1) :=
    lt_of_le_of_lt (by exact_mod_cast hv : (2:ℕ)^(u+1) ≤ 3^d) (span_max d (by omega))
  have h : u+1 < 317*d/200+1 := lt_of_not_ge fun h =>
    ht.not_ge (Nat.pow_le_pow_right (by decide) h)
  unfold span
  omega

theorem edge_raw : ∀ d < 177,
    5^(span d) * 2^(d+18) * ((1000+gain d) * localSeed (d+4) * 1075^(p d) * 1030^(q d)) ≤
    4^(span d) * 3^(d+18) * (5650*1000*1000^(p d+q d)) := by decide +kernel

theorem edge_price {d : ℕ} (hd : d ≤ 176) :
    (5/4:ℝ)^span d / (3/2:ℝ)^(d+18) ≤ steepBound d := by
  have hn : 0 < localSeed (d+4) := by unfold localSeed; split <;> decide
  have h : (5:ℝ)^(span d) * 2^(d+18) *
      ((1000+(gain d:ℝ)) * localSeed (d+4) * 1075^(p d) * 1030^(q d)) ≤
      4^(span d) * 3^(d+18) * (5650*1000*(1000:ℝ)^(p d+q d)) := by
    exact_mod_cast edge_raw d (by omega)
  rw [pow_add (1000:ℝ)] at h
  rw [steepBound,shortBound,min_eq_right (by omega : d+4 ≤ 180),localWeight,
    show (1.075:ℝ) = 1075/1000 by norm_num,show (1.030:ℝ) = 1030/1000 by norm_num,
    show (5.65:ℝ) = 5650/1000 by norm_num,div_pow,div_pow,div_pow,div_pow]
  change (5:ℝ)^span d / 4^span d / (3^(d+18)/2^(d+18)) ≤
    (5650:ℝ)/1000/((localSeed (d+4):ℝ)/1000 * (1075^(p d)/1000^(p d)) *
    (1030^(q d)/1000^(q d))) / (1+(gain d:ℝ)/1000)
  field_simp
  linarith only [h]

theorem small_mass {V : Finset BWord} {t d : ℕ} (h : V ⊆ allWords t)
    (hc : ∀ v ∈ V, d+18 ≤ ones v) (hd : d ≤ 176) (ht : t ≤ span d) :
    bmass V ≤ steepBound d := by
  have hl (v : BWord) (hv : v ∈ V) : ((2:ℝ)^v.length)⁻¹ ≤
      (3/2:ℝ)^ones v / 2^t / (3/2:ℝ)^(d+18) := by
    rw [mem_allWords.mp (h hv),le_div_iff₀ (by positivity),inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hc v hv)) (by positivity)
  refine (sum_le_sum hl).trans ?_
  rw [← sum_div,← sum_div]
  refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)) (by positivity))
    (by positivity)) ?_
  rw [Kraw.weight_sum,← div_pow,show ((1+3/2)/2:ℝ)=5/4 by norm_num]
  exact (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht)
    (by positivity)).trans (edge_price hd)

#print axioms span_ok
#print axioms edge_price
#print axioms small_mass
end
end CollatzLocal.Narrow.Slide
end
