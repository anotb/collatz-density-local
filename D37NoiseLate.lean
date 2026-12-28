module
public import D37NoiseLateSum

/-! No clocked transform estimate is required on the last three bands. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
open Finset Hulls
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16384
set_option exponentiation.threshold 6500

def single (z : ℕ → ℝ) : Columns where
  counts := range 1392
  groups := range 1392
  c := fun b i => if b=i then z i ^ 2 else 0
  pos := by intros; split <;> positivity

theorem relay_single (z x : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i) (hx : ∀ i, 0 ≤ x i) :
    (single z).relay x = ∑ i ∈ range 1392, z i*x i := by
  unfold Columns.relay single
  dsimp only
  refine sum_congr rfl fun b hb => ?_
  rw [sum_eq_single_of_mem b hb,ite_eq_left rfl,← mul_pow,
    Real.sqrt_sq (mul_nonneg (hz b) (hx b))]
  intro i _ hi
  rw [ite_eq_right (Ne.symm hi),zero_mul]

theorem toll_single (z E : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (single z).toll E = (∑ i ∈ range 1392, z i*√(E i))^2 := by
  unfold Columns.toll single
  dsimp only
  refine congrArg (·^2) (sum_congr rfl fun b hb => ?_)
  rw [sum_eq_single_of_mem b hb,ite_eq_left rfl,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (hz b)]
  intro i _ hi
  rw [ite_eq_right (Ne.symm hi),zero_mul]

def model (r : ℕ) := single (balance (616+stop (r+1)) (mesh r))

theorem sufficient {r : ℕ} (hr : r < steps) (hl : 72 ≤ r) : Controls (model r) r := by
  intro a ha han ξ hξ x hx
  unfold model
  rw [relay_single _ _ (balance_nonneg _ _) hx]
  have hm := (last_three r hr hl).1
  have hn := (schedule.2.2 r hr).2.2.1
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (after_wave hm ha (han.trans hn) _ i hξ) (hx i)

theorem late_toll (d : Datum) {r : ℕ} (hr : r < steps) (hl : 72 ≤ r) :
    (model r).toll (slicePrice d (r+1)) ≤ ((quota r:ℝ)/10^6)^2 := by
  rw [model,toll_single _ _ (balance_nonneg _ _)]
  refine pow_le_pow_left₀ (sum_nonneg fun i _ =>
    mul_nonneg (balance_nonneg _ _ _) (Real.sqrt_nonneg _)) ?_ 2
  have h := (cheap_slots hr hl).2.2
  have he (i : ℕ) : √(slicePrice d (r+1) i) ≤ (41/100:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,half_cap d hr hl i⟩
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i)
    (balance_nonneg _ _ _)) ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (at_all _ _) (by positivity : (0:ℝ) ≤ 41/100)).trans h

theorem late_bill {d : Datum} (hd : validCell d) {r : ℕ} (hr : r < steps) (hl : 72 ≤ r) :
    bill mesh (fun j => live d (stop j)) r ≤ ((quota r:ℝ)/10^6)^2 :=
  (bill_upper hd hr (sufficient hr hl)).trans (late_toll d hr hl)

#print axioms relay_single
#print axioms toll_single
#print axioms sufficient
#print axioms late_toll
#print axioms late_bill
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
end
