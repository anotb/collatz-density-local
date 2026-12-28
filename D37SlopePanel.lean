module
public import D37SlopeData
public import D37PanelConclude
public import D37SlopePanelRows

/-! The signed Fourier bound chooses one residue row independently of
the slope and the level. Scaling by the common squared denominator
transfers each of the twenty integer bounds with no rounding cost. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.VectorRoot.Sweep.Panel
open Batch Finset CollatzPosDens
open Tape Tape.Board

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 6000000

namespace SlopeBook
variable {s x y i a : ℕ}

theorem level_le (r : ℕ) (h : ‖refLawDft s (x : ResidueGroup s)‖ ≤ (y:ℝ)/K) :
    (K:ℝ)^2 * ((SlopeRaw.weights r s:ℝ) * ‖refLawDft s (x : ResidueGroup s)‖^2) ≤
      ((SlopeRaw.weights r s * y^2 : ℕ) : ℝ) := by
  have hK := kpos
  calc
    _ ≤ (K:ℝ)^2 * ((SlopeRaw.weights r s:ℝ) * ((y:ℝ)/K)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)) (by positivity)
    _ = _ := by
      rw [Nat.cast_mul,Nat.cast_pow,div_pow]
      field_simp

theorem sum_le (r : ℕ)
    (hd : ∀ s, 11 ≤ s → s ≤ 10+i →
      ‖refLawDft s (x : ResidueGroup s)‖ ≤ (digit a (117+s):ℝ)/K) :
    (K:ℝ)^2 * (∑ s ∈ Icc 11 (10+i),
      (SlopeRaw.weights r s:ℝ) * ‖refLawDft s (x : ResidueGroup s)‖^2) ≤
      (total r a i : ℝ) := by
  induction i with
  | zero =>
    rw [Icc_eq_empty_of_lt (by decide : 10+0 < (11:ℕ)),sum_empty,mul_zero]
    exact Nat.cast_nonneg _
  | succ i ih =>
    have hh := ih (fun s l u => hd s l (by omega))
    have hr := level_le r (hd (11+i) (by omega) (by omega))
    have he : Icc 11 (10+(i+1)) = insert (11+i) (Icc 11 (10+i)) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    have hn : 11+i ∉ Icc 11 (10+i) := by simp only [mem_Icc]; omega
    rw [he,sum_insert hn,mul_add,total,Nat.cast_add,add_comm (total r a i : ℝ)]
    exact add_le_add hr hh

theorem all_levels (r : ℕ) (hr : r < 20) (hd : ∀ s, 11 ≤ s → s ≤ 80 →
      ‖refLawDft s (x : ResidueGroup s)‖ ≤ (value board (pos x) s : ℝ)/K) :
    (∑ s ∈ Icc 11 80, (SlopeRaw.weights r s:ℝ) * ‖refLawDft s (x : ResidueGroup s)‖^2) ≤
      (SlopeRaw.cap r:ℝ) := by
  have hK := kpos
  apply (mul_le_mul_iff_of_pos_left (show (0:ℝ) < (K:ℝ)^2 by positivity)).mp
  have hh := sum_le r (a:=block board.left (pos x)) (x:=x) (i:=70) hd
  exact hh.trans (by exact_mod_cast rows (pos x) (pos_lt x) r hr)

end SlopeBook

theorem slopes (r : ℕ) (hr : r < 20) (z : ℕ) (hz : z < 3^80) (hu : ¬3 ∣ z) :
    (∑ s ∈ Icc 11 80, (SlopeRaw.weights r s : ℝ) * ‖refLawDft s (z : ResidueGroup s)‖^2) ≤
      (SlopeRaw.cap r:ℝ) := by
  let x : ResidueGroup 80 := z
  have hv : x.val = z := by
    dsimp [x]
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt hz
  have hx : IsUnit x := by
    rw [← isResidueUnit_iff_isUnit (by decide : 0 < 80),isResidueUnit_iff,hv]
    exact hu
  apply SlopeBook.all_levels r hr
  intro s _ hs
  have hh := signed (ready orbit small pages) hs x hx
  rw [Narrow.DensityRoute.Port.Variation.Phase.val,chart,hv] at hh
  exact hh.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) kpos.le)

#print axioms SlopeBook.level_le
#print axioms SlopeBook.all_levels
#print axioms slopes
end CollatzLocal.VectorRoot.Sweep.Panel
end
end
