module
public import D37NoiseCell

/-! Uniform upper bounds on the mean of every stopped head. The guard is
retained in the output. Releasing it in the counting bound gives an ordinary
binomial convolution, also available as an integer coefficient. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime Calendar.Digits
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 7000

theorem head_count (d : Datum) (s i : ℕ) :
    (heads d s i).card ≤
      ∑ v ∈ allWords s, ∑ k ∈ Icc d.lo d.hi, if ones v+k=i then (d.H k).card else 0 := by
  classical
  let A := headsAt d.origin d.h d.lo d.hi
  have hu (u : BWord) (hu : u ∈ A) : ones u ∈ Icc d.lo d.hi := by
    obtain ⟨_,hl,hr,_⟩ := headsAt_mem.mp hu
    exact mem_Icc.mpr ⟨hl,hr⟩
  refine le_trans (b:=∑ u ∈ A, ∑ v ∈ allWords s, if ones v+ones u=i then 1 else 0) ?_ ?_
  · rw [heads,guarded]
    refine card_biUnion_le.trans (sum_le_sum fun u _ => ?_)
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    refine card_image_le.trans (card_le_card ?_)
    intro v hv
    obtain ⟨hv,⟨hl,hr⟩,_⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,by omega⟩
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun v _ => ?_)
  rw [← sum_fiberwise_of_maps_to (s:=A) (g:=ones) hu]
  refine sum_congr rfl fun k _ => ?_
  have hh : A.filter (fun u => ones u = k) = d.H k := rfl
  rw [hh]
  by_cases h : ones v+k=i
  · rw [ite_eq_left h]
    conv_rhs => rw [← Nat.mul_one (d.H k).card,← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun u hw => ?_
    rw [(mem_filter.mp hw).2,ite_eq_left h]
  rw [ite_eq_right h]
  exact sum_eq_zero fun u hw => by rw [(mem_filter.mp hw).2,ite_eq_right h]

def income (d : Datum) (s i : ℕ) :=
  ∑ v ∈ allWords s, ∑ k ∈ Icc d.lo d.hi, if ones v+k=i then code k else 0

theorem income_bound {d : Datum} (hd : validCell d) (s i : ℕ) :
    mass d s i ≤ 751*(income d s i:ℝ)/(10^9*2^s) := by
  have hc : ((heads d s i).card:ℝ) ≤
      ∑ v ∈ allWords s, ∑ k ∈ Icc d.lo d.hi, if ones v+k=i then ((d.H k).card:ℝ) else 0 :=
    by exact_mod_cast head_count d s i
  rw [mass,pow_add,← div_div,← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc Seed.scale_pos.le)
    (by positivity)) ?_
  simp only [income,Nat.cast_sum,mul_sum,sum_div]
  refine sum_le_sum fun v _ => sum_le_sum fun k hk => ?_
  split
  · exact (cell_code hd hk).1
  simp

def unitBase := 2^2100
def start (d : Datum) := ∑ k ∈ Icc d.lo d.hi, code k * unitBase^k
def deposited (d : Datum) (s i : ℕ) := read unitBase i ((unitBase+1)^s * start d)

theorem deposited_eq {d : Datum} (hd : validCell d) {s : ℕ} (hs : s ≤ 2000) (i : ℕ) :
    deposited d s i = income d s i := by
  have hl : 2^s * (∑ k ∈ Icc d.lo d.hi, code k) < unitBase := by
    have hh := hd.2.2.2
    have ha := sum_le_sum fun k (hk : k ∈ Icc d.lo d.hi) => (cell_code hd hk).2
    rw [sum_const,smul_eq_mul,Nat.card_Icc] at ha
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
      (ha.trans (Nat.mul_le_mul_right _ (by omega : d.hi+1-d.lo ≤ 315)))) ?_
    decide +kernel
  exact convolve (P:=start d) rfl (by decide +kernel) hl i

#print axioms head_count
#print axioms income_bound
#print axioms deposited_eq
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
