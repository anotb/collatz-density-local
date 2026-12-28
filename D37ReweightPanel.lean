module
public import D37ReweightData
public import D37PanelConclude
public import D37ReweightPanelRows

/-! One signed residue row prices all seventy normalized squares.
Changing the denominator requires no change to the orbit or its grid. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.VectorRoot.Sweep.Panel
open Batch Finset CollatzPosDens
open Tape Tape.Board _root_.CollatzLocal.Narrow.DensityRoute.Port.Variation

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 6000000

namespace Reprice
variable {s x y i r : ℕ}

theorem cost_le (u : ℕ) (h : ‖refLawDft s (x : ResidueGroup s)‖ ≤ (y:ℝ)/K) :
    (1000000:ℝ) * (‖refLawDft s (x : ResidueGroup s)‖ / Crest.Reweight.price u s)^2 ≤
      (cost u s y : ℝ) := by
  have hK := kpos
  have hf := Crest.Reweight.fee_pos u s
  have hp := Crest.Reweight.positive u s
  have hn : 1000000 * (2^128 * y^2) ≤ cost u s y * (K^2 * Crest.Reweight.feeSq u s) := by
    have hk : 0 < K := by decide
    have hd : 0 < K^2 * Crest.Reweight.feeSq u s := by positivity
    exact (Nat.lt_mul_div_succ _ hd).le.trans_eq (Nat.mul_comm _ _)
  have hr : (1000000:ℝ) * (2^128 * (y:ℝ)^2) ≤
      (cost u s y:ℝ) * ((K:ℝ)^2 * (Crest.Reweight.feeSq u s:ℝ)) := by exact_mod_cast hn
  have hsq : Crest.Reweight.price u s ^ 2 = (Crest.Reweight.feeSq u s : ℝ)/2^128 :=
    Real.sq_sqrt (by positivity)
  calc
    _ ≤ (1000000:ℝ) * (((y:ℝ)/K) / Crest.Reweight.price u s)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hp.le)
        (div_le_div_of_nonneg_right h hp.le) 2) (by positivity)
    _ = (1000000:ℝ) * (2^128 * (y:ℝ)^2) / ((K:ℝ)^2 * Crest.Reweight.feeSq u s) := by
      rw [div_pow,div_pow,hsq]
      field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr hr

theorem sum_le (u : ℕ)
    (hd : ∀ s, 11 ≤ s → s ≤ 10+i →
      ‖refLawDft s (x : ResidueGroup s)‖ ≤ (digit r (117+s):ℝ)/K) :
    (1000000:ℝ) * (∑ s ∈ Icc 11 (10+i),
      (‖refLawDft s (x : ResidueGroup s)‖ / Crest.Reweight.price u s)^2) ≤
      (total u r i : ℝ) := by
  induction i with
  | zero =>
    rw [Icc_eq_empty_of_lt (by decide : 10+0 < (11:ℕ)),sum_empty,mul_zero]
    exact Nat.cast_nonneg _
  | succ i ih =>
    have hh := ih (fun s a b => hd s a (by omega))
    have hr := cost_le u (hd (11+i) (by omega) (by omega))
    have he : Icc 11 (10+(i+1)) = insert (11+i) (Icc 11 (10+i)) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    have hn : 11+i ∉ Icc 11 (10+i) := by simp only [mem_Icc]; omega
    rw [he,sum_insert hn,mul_add,total,Nat.cast_add,add_comm (total u r i : ℝ)]
    exact add_le_add hr hh

theorem all_levels (u : ℕ) (hd : ∀ s, 11 ≤ s → s ≤ 80 →
      ‖refLawDft s (x : ResidueGroup s)‖ ≤ (value board (pos x) s : ℝ)/K) :
    (∑ s ∈ Icc 11 80, (‖refLawDft s (x : ResidueGroup s)‖ / Crest.Reweight.price u s)^2) ≤
      (3999037:ℝ)/1000000 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000000),mul_comm]
  have hh := sum_le u (r:=block board.left (pos x)) (x:=x) (i:=70) hd
  exact hh.trans (by exact_mod_cast cap u (pos_lt x))

end Reprice

theorem reweighted_upper : Crest.Reweight.Weighted ((3999037:ℝ)/1000000) := by
  intro u z hz hu
  let x : ResidueGroup 80 := z
  have hv : x.val = z := by
    dsimp [x]
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt hz
  have hx : IsUnit x := by
    rw [← isResidueUnit_iff_isUnit (by decide : 0 < 80),isResidueUnit_iff,hv]
    exact hu
  apply Reprice.all_levels
  intro s _ hs
  have hh := signed (ready orbit small pages) hs x hx
  rw [Phase.val,chart,hv] at hh
  exact hh.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) kpos.le)

theorem reweighted : Crest.Reweight.Weighted 4 := by
  intro u z hz hu
  exact (reweighted_upper u z hz hu).trans (by norm_num)

#print axioms Reprice.cost_le
#print axioms Reprice.all_levels
#print axioms reweighted_upper
#print axioms reweighted
end CollatzLocal.VectorRoot.Sweep.Panel
end
end
