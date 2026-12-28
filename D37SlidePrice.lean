module
public import D37SlideTime
public import D37SlideRaw

/-! Convert the exact short profile to a decreasing integer majorant. -/
@[expose] public section
namespace CollatzLocal.Narrow.Slide
open _root_.CollatzLocal SlideRaw
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4100000
set_option exponentiation.threshold 6000

theorem cheaper : Antitone token := by
  refine antitone_nat_of_succ_le fun d => ?_
  rcases lt_or_ge d 176 with h|h
  · exact decreasing d h
  unfold token
  rw [min_eq_left h,min_eq_left (by omega : 176 ≤ d+1)]

def p (d : ℕ) := min (d+4) 85 - 16
def q (d : ℕ) := d+4-85

theorem rate_check : ∀ d < 177, 1 ≤ d →
    5650*1000*1000^(p d+q d)*10^10 ≤
      token d * ((1000+gain d) * localSeed (d+4) * 1075^(p d) * 1030^(q d)) := by
  decide +kernel

theorem lookup {d : ℕ} (hd : d ≤ 176) :
    min 1 (steepBound d) ≤ (token d:ℝ) / 10^10 := by
  rcases Nat.eq_zero_or_pos d with rfl|hp
  · rw [show token 0 = 10^10 by decide +kernel]
    exact (min_le_left _ _).trans (by norm_num)
  apply (min_le_right _ _).trans
  have hn : 0 < localSeed (d+4) := by unfold localSeed; split <;> decide
  have h : (5650:ℝ)*1000*1000^(p d+q d)*10^10 ≤
      token d * ((1000+(gain d:ℝ)) * localSeed (d+4) * 1075^(p d) * 1030^(q d)) := by
    exact_mod_cast rate_check d (by omega) hp
  rw [pow_add] at h
  rw [steepBound,shortBound,min_eq_right (by omega : d+4 ≤ 180),localWeight,
    show (1.075:ℝ) = 1075/1000 by norm_num,show (1.030:ℝ) = 1030/1000 by norm_num,
    show (5.65:ℝ) = 5650/1000 by norm_num,div_pow,div_pow]
  change (5650:ℝ)/1000/((localSeed (d+4):ℝ)/1000 * (1075^(p d)/1000^(p d)) *
    (1030^(q d)/1000^(q d))) / (1+(gain d:ℝ)/1000) ≤ _
  field_simp
  linarith only [h]

theorem scalar {e d K : ℕ} (he : e ≤ d) (h : K ≤ 176) :
    min 1 (steepBound (min d K)) ≤ (token (min e K):ℝ) / 10^10 :=
  (lookup ((min_le_right d K).trans h)).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (cheaper (min_le_min_right K he))) (by positivity))

#print axioms cheaper
#print axioms lookup
#print axioms scalar
end
end CollatzLocal.Narrow.Slide
end
