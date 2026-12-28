module
public import D37NoiseMarker
public import D37NoiseCoin

/-! Condition through the last specified bit. Each completed bit word then
has an unmarked remainder of known conductor. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime Hulls
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 32768
set_option exponentiation.threshold 6500

theorem reduced {Q b j : ℕ} (hj : 39 ≤ j) (hc : b+j ≤ Q)
    {x : ResidueGroup Q} (hx : IsUnit x) :
    ‖refLawDft Q (3^b*x)‖ ≤ (coin j:ℝ)/10^10 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : b ≤ Q)
  rw [Nat.add_comm] at hr
  subst Q
  rw [refLawDft_three_pow_mul]
  exact cheap hj (by omega : j ≤ r) (hx.map _)

theorem word {Q b j : ℕ} (v : BWord) (hj : 39 ≤ j) (hc : b+j+ones v ≤ Q)
    {x : ResidueGroup Q} (hx : IsUnit x) :
    ‖lawFT (bT Q (Q-ones v) v (refDensity (Q-ones v))) (3^b*x)‖ ≤
    (coin j:ℝ)/10^10 /2^v.length := by
  have h0 : ones v ≤ Q := by omega
  rw [lawFT_bT v h0,norm_mul,norm_mul,norm_inv,norm_pow,fxChar_norm_eq_one,mul_one,
    mul_assoc (3^b) x,map_mul,map_pow,map_ofNat,lawFT_ref,div_eq_inv_mul _ ((2:ℝ)^v.length)]
  have he : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_left (reduced hj (by omega : b+j ≤ Q-ones v)
    ((Marked.unit_shift hx v.length).map _)) (by positivity)

def chargeAt (H m i : ℕ) (k : Fin 8) :=
  (∑ v ∈ endings H i k, (coin (m+1-(i+ones v)):ℝ)) /
    (10^10*2^((Calendar.first k).date-H))

theorem over_words {Q b : ℕ} (m H i : ℕ) (k : Fin 8)
    (hw : ∀ v ∈ endings H i k, 39 ≤ m+1-(i+ones v) ∧
      b+(m+1-(i+ones v))+ones v ≤ Q)
    {z : ResidueGroup Q} (hz : IsUnit z) :
    ‖lawFT (refHead Q (endings H i k)) (3^b*z)‖ ≤ chargeAt H m i k := by
  unfold refHead headLaw
  rw [lawFT_sum (endings H i k) (fun v => bT Q (Q-ones v) v (refDensity (Q-ones v))),
    chargeAt,sum_div]
  refine (norm_sum_le ..).trans (sum_le_sum fun v hv => ?_)
  have hh := mem_allWords.mp (mem_filter.mp hv).1
  rw [← div_div,← hh]
  exact word v (hw v hv).1 (hw v hv).2 hz

theorem after_bits {m a : ℕ} (hm : 1429 ≤ m) (ha : m < a) (hu : a ≤ 1560)
    (H i : ℕ) (k : Fin 8) {x : Z} (hx : IsUnit x) :
    ‖column H a x i k‖ ≤ chargeAt H m i k := by
  have hp (v : BWord) (hv : v ∈ endings H i k) :
      39 ≤ m+1-(i+ones v) ∧ 1560-a+(m+1-(i+ones v))+ones v ≤ 1560-i := by
    have hy := (mem_filter.mp hv).2.2
    have hmax := (first_range k).2
    omega
  exact over_words m H i k hp (hx.map (residueReduction (Nat.sub_le 1560 i)))

def balance (H m i : ℕ) : ℝ := (1/8) * ∑ k, chargeAt H m i k

theorem balance_nonneg (H m i : ℕ) : 0 ≤ balance H m i := by
  rw [balance]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))

theorem mean_eight (f : Fin 8 → ℂ) (g : Fin 8 → ℝ)
    (h : ∀ k, ‖f k‖ ≤ g k) :
    ‖(1/8:ℂ) * ∑ k, f k‖ ≤ (1/8:ℝ) * ∑ k, g k := by
  have he : ‖(1/8:ℂ)‖ = (1/8:ℝ) := by norm_num
  rw [norm_mul,he]
  exact mul_le_mul_of_nonneg_left
    ((norm_sum_le ..).trans (sum_le_sum fun k _ => h k)) (by norm_num)

theorem after_wave {m a : ℕ} (hm : 1429 ≤ m) (ha : m < a) (hu : a ≤ 1560)
    (H i : ℕ) {ξ : ResidueGroup a} (hξ : IsUnit ξ) :
    ‖wave H ξ i‖ ≤ balance H m i := by
  obtain ⟨x,hx,e⟩ := move_unit (by omega : 0<a) hu hξ H
  have h (k : Fin 8) := after_bits (x:=x) hm ha hu H i k hx
  rw [congrFun e i]
  exact mean_eight (Hulls.column H a x i) (chargeAt H m i) h

#print axioms word
#print axioms after_bits
#print axioms after_wave
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
end
