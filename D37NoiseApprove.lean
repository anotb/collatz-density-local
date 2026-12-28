module
public import D37NoiseCollect
public import D37NoiseRawTotal

/-! All integer charges are independent of the character estimates.
Only the fixed clock inequalities refer to frequencies. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset _root_.CollatzLocal NoiseRaw
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 8500

def Receipts (d : Datum) (xs : List NoiseRaw.Row) : Prop :=
  d.lo = 188 ∧ steps ≤ xs.length ∧
  (∀ i < steps, (recordAt xs i).delay = stop (i+1)) ∧
  All (d.hi+1-d.lo) xs ∧ spent xs steps ≤ d.sigma^2*10^12

def Tests (xs : List NoiseRaw.Row) : Prop :=
  ∀ r < steps, ClockTest r (line (recordAt xs r))

theorem spent_sum (xs : List NoiseRaw.Row) (n : ℕ) :
    (spent xs n:ℝ) = ∑ i ∈ range n, ((recordAt xs i).cap:ℝ) := by
  induction n with
  | zero => simp [spent]
  | succ n ih => rw [spent,Nat.cast_add,ih,sum_range_succ]

theorem cost {d : Datum} {xs : List NoiseRaw.Row} (hd : validCell d) (hp : Receipts d xs) :
    ∑ i ∈ range steps, (bank (i+1) (line (recordAt xs i))).toll (slicePrice d (i+1)) ≤
      d.variance := by
  obtain ⟨hl,hn,hs,ha,hb⟩ := hp
  have ht (i : ℕ) (hi : i ∈ range steps) :=
    exact_payment hd hl (i+1) (schedule.2.2 i (mem_range.mp hi)).2.2.2.2.1
      (recordAt xs i) (hs i (mem_range.mp hi)) (member ha i ((mem_range.mp hi).trans_le hn))
  refine (sum_le_sum ht).trans ?_
  rw [← sum_div,← spent_sum,Datum.variance]
  have h : (spent xs steps:ℝ) ≤ (d.sigma:ℝ)^2*10^12 := by exact_mod_cast hb
  linarith only [h]

theorem priced {d : Datum} {xs : List NoiseRaw.Row} (hd : validCell d) (hp : Receipts d xs)
    (ht : Tests xs) : Priced d :=
  ⟨fun r => bank (r+1) (line (recordAt xs r)),fun i hi => controls (ht i hi),cost hd hp⟩

#print axioms spent_sum
#print axioms cost
#print axioms priced
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
