module
public import D37NoiseUnit

/-! A single primitive numerator for the eight clocks and all remaining
counts. Above the conductor the transform equals a binomial probability. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 16384
set_option exponentiation.threshold 7000

def entryMass (H i : ℕ) : ℝ := (1/8) * ∑ k, bmass (endings H i k)

def column (H a : ℕ) (x : Z) (i : ℕ) (k : Fin 8) :=
  lawFT (lastLaw H k i) (3^(1560-a)*residueReduction (Nat.sub_le 1560 i) x)

def joint (H a : ℕ) (x : Z) (i : ℕ) : ℂ :=
  (1/8) * ∑ k, column H a x i k

theorem move_unit {a : ℕ} (ha : 0 < a) (hn : a ≤ 1560)
    {ξ : ResidueGroup a} (hξ : IsUnit ξ) (H : ℕ) :
    ∃ x : Z, IsUnit x ∧ wave H ξ = joint H a x := by
  have hval : (ξ.val : Z).val = ξ.val :=
    ZMod.val_natCast_of_lt ((val_lt_three_pow ξ).trans_le (Nat.pow_le_pow_right (by decide) hn))
  have hu : IsUnit (ξ.val : Z) := by
    rw [← isResidueUnit_iff_isUnit (ha.trans_le hn),isResidueUnit_iff,hval]
    exact isResidueUnit_iff.mp ((isResidueUnit_iff_isUnit ha ξ).mpr hξ)
  refine ⟨_,Marked.unit_shift hu H,?_⟩
  funext i
  rw [wave,joint]
  refine congrArg ((1/8:ℂ)*·) (sum_congr rfl fun k _ => ?_)
  rw [afterHead,freq,mul_assoc,map_mul,map_pow,map_ofNat,column]

theorem ends_bound {H i : ℕ} {k : Fin 8} {w : BWord} (hw : w ∈ endings H i k) :
    ones w ≤ 1560-i := by
  have h := (mem_filter.mp hw).2.2.trans (Calendar.first_bound k).1.le
  omega

theorem column_exact {i a : ℕ} (h : a ≤ i) (x : Z) (H : ℕ) (k : Fin 8) :
    column H a x i k = (bmass (endings H i k):ℂ) := by
  have hz : (3:ResidueGroup (1560-i))^(1560-a) = 0 := by
    rw [show 1560-a = 1560-i+((1560-a)-(1560-i)) by omega,pow_add,
      three_pow_self_residueGroup,zero_mul]
  rw [column,hz,zero_mul,lawFT_zero]
  exact congrArg Complex.ofReal
    (residueAvg_sum_bT_refDensity (endings H i k) (fun _ hw => ends_bound hw))

theorem joint_exact {i a : ℕ} (h : a ≤ i) (x : Z) (H : ℕ) :
    joint H a x i = (entryMass H i:ℂ) := by
  simp only [joint,column_exact h,entryMass,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_sum]

theorem amp_le_mean {q : ℕ} {f : ResidueGroup q → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ResidueGroup q) :
    ‖lawFT f x‖ ≤ residueAvg q f := by
  rw [lawFT,norm_mul,norm_inv,norm_pow,residueAvg_def,fxDft]
  norm_num
  refine (norm_sum_le ..).trans (sum_le_sum fun y _ => ?_)
  rw [norm_mul,fxChar_norm_eq_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf y)]

theorem column_cap (H a : ℕ) (x : Z) (i : ℕ) (k : Fin 8) :
    ‖column H a x i k‖ ≤ bmass (endings H i k) := by
  refine le_trans (amp_le_mean (f:=lastLaw H k i) ?_ _) ?_
  · intro y
    unfold lastLaw refHead headLaw
    exact sum_nonneg fun _ _ => bT_nonneg (fun _ => refDensity_nonneg _ _) _
  exact (residueAvg_sum_bT_refDensity (endings H i k) (fun _ hw => ends_bound hw)).le

theorem joint_cap (H a : ℕ) (x : Z) (i : ℕ) : ‖joint H a x i‖ ≤ entryMass H i := by
  rw [joint,norm_mul,entryMass]
  have h : ‖(1/8:ℂ)‖ = (1/8:ℝ) := by norm_num
  rw [h]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun k _ =>
    column_cap H a x i k)) (by norm_num)

def Residual (r : ℕ) (l : Line) : Prop :=
  ∀ a, mesh r < a → a ≤ mesh (r+1) → ∀ x : Z, IsUnit x →
    Dual (range 1392) (diagonal (r+1) l) (fun i => ‖joint (616+stop (r+1)) a x i‖)

theorem from_residual {r : ℕ} (hr : r < steps) {l : Line} (h : Residual r l) :
    ClockTest r l := by
  apply (unit_iff r l).mp
  intro a ha hn ξ hξ
  obtain ⟨_,hr',hu,_⟩ := schedule.2.2 _ hr
  obtain ⟨x,hx,e⟩ := move_unit (lt_of_le_of_lt ((by decide : 0 ≤ 37).trans hr') ha)
    (hn.trans hu) hξ (616+stop (r+1))
  rw [e]
  exact h a ha hn x hx

#print axioms move_unit
#print axioms joint_exact
#print axioms joint_cap
#print axioms from_residual
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
