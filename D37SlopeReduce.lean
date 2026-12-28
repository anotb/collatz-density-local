module
public import D37TwiceBands
public import D37SlopeData

/-! A separate quadratic multiplier for each of the 61 positions. For every
admissible depth the sum is bounded by one 70-term sum on the same residue. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Slope
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal Hulls NoiseRaw
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 50000
variable {r a d s : ℕ} {x : Z}

def Charge (r : ℕ) : Prop :=
  ∀ z : ℕ, z < 3^80 → ¬ 3 ∣ z →
    (∑ s ∈ Icc 11 80, (SlopeRaw.weights r s:ℝ) * ‖refLawDft s (z:ResidueGroup s)‖^2) ≤
    (SlopeRaw.cap r : ℝ)

theorem Charge.extend (hc : Charge r) (z : ℕ) (hz : ¬3 ∣ z) :
    (∑ s ∈ Icc 11 80, (SlopeRaw.weights r s:ℝ) * ‖refLawDft s (z:ResidueGroup s)‖^2) ≤
    (SlopeRaw.cap r : ℝ) := by
  have hd : 3 ∣ (3:ℕ)^80 := dvd_pow_self 3 (by decide : 80 ≠ 0)
  have hu : ¬ 3 ∣ z % 3^80 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd z hd]
    exact mt Nat.dvd_of_mod_eq_zero hz
  refine le_trans ?_ (hc (z % 3^80) (Nat.mod_lt _ (by positivity)) hu)
  refine le_of_eq (sum_congr rfl fun s hs => ?_)
  have hd' : 3^s ∣ (3:ℕ)^80 := pow_dvd_pow _ (mem_Icc.mp hs).2
  have eq : ((z % 3^80 : ℕ) : ResidueGroup s) = (z : ResidueGroup s) := by
    rw [← ZMod.natCast_mod (z % 3^80) (3^s),Nat.mod_mod_of_dvd z hd',ZMod.natCast_mod]
  rw [eq]

theorem exact_prices : ∀ r < 20, ∀ i < 61,
    SlopeRaw.t r (11+i) * 2^128 ≤ SlopeRaw.weights r (11+i) * Ramp.feeSq (11+i) :=
  by decide +kernel

theorem increase (hr : r < 20) (hd : 11 ≤ d) (hs : d ≤ s) (hu : s ≤ 80) :
    SlopeRaw.weights r d ≤ SlopeRaw.weights r s := by
  induction s, hs using Nat.le_induction with
  | base => exact le_rfl
  | succ s h ih =>
    have h1 := SlopeRaw.monotone r hr (s-11) (by omega)
    rw [Nat.add_sub_of_le (by omega : 11 ≤ s)] at h1
    exact (ih (by omega)).trans h1

theorem term (hr : r < 20) (hd : 11 ≤ d) (he : d ≤ 71) (hs : d ≤ s)
    (hu : s ≤ 80) (v : ℝ) :
    (SlopeRaw.t r d : ℝ) * (v/Ramp.price d)^2 ≤ (SlopeRaw.weights r s : ℝ)*v^2 := by
  have ht := exact_prices r hr (d-11) (by omega)
  rw [Nat.add_sub_of_le hd] at ht
  have hj := ht.trans (Nat.mul_le_mul_right _ (increase hr hd hs hu))
  have hn : (SlopeRaw.t r d : ℝ) ≤ (SlopeRaw.weights r s : ℝ)*Ramp.price d^2 := by
    rw [Ramp.price,Real.sq_sqrt (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast hj
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos (Ramp.positive d) 2)]
  exact (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans_eq (by ring)

theorem shared_of (hr : r < 20) (hc : Charge r)
    (ha : mesh r < a) (hb : a ≤ mesh (r+1)) (hx : IsUnit x) :
    (∑ i ∈ Twice.slots r, (SlopeRaw.t r (PremiumRaw.start r+1-i):ℝ)*Twice.part x a r i ^2) ≤
      (SlopeRaw.cap r : ℝ) := by
  have h46 : r < 46 := by omega
  have hx' := isResidueUnit_iff.mp ((isResidueUnit_iff_isUnit (by decide : 0 < 1560) x).mpr hx)
  have hij : Set.InjOn (fun i => a-i) (Twice.slots r) := by
    intro i hi j hj he
    have := (Twice.depth h46 ha hb hi).1
    have := (Twice.depth h46 ha hb hj).1
    dsimp only at he
    omega
  have hs : (Twice.slots r).image (fun i => a-i) ⊆ Icc 11 80 := by
    intro s h'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact mem_Icc.mpr (Twice.depth h46 ha hb hi).2.2
  refine le_trans ?_ (hc.extend x.val hx')
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun s => (SlopeRaw.weights r s:ℝ) * ‖refLawDft s (x.val:ResidueGroup s)‖^2)
    hs (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  rw [sum_image hij]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,hl,hh⟩ := Twice.slot_bounds h46 hi
  obtain ⟨_,ho,_,hu⟩ := Twice.depth h46 ha hb hi
  exact term hr hl hh ho hu _

#print axioms exact_prices
#print axioms Charge.extend
#print axioms increase
#print axioms term
#print axioms shared_of
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Slope
end
