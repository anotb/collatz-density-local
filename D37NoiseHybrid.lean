module
public import D37NoiseLate
public import D37NoiseApprove

/-! Replace the last three numerical offers by a proved tail. For the
earlier offers the only input left is the clock transform on each band. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
open Finset Hulls _root_.CollatzLocal NoiseRaw
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 6000

def Short (xs : List NoiseRaw.Row) : Prop :=
  ∀ r < 72, UnitTest r (line (recordAt xs r))

def room (d : Datum) (xs : List NoiseRaw.Row) : Prop :=
  spent xs steps + (3446^2 + 885^2 + 400^2) * 10^12 ≤ d.sigma^2 * 10^12

def debit (d : Datum) (i : ℕ) := bill mesh (fun j => live d (stop j)) i

theorem early {d : Datum} {xs : List NoiseRaw.Row} (hd : validCell d)
    (hp : Receipts d xs) (ht : Short xs) :
    ∑ i ∈ range 72, debit d i ≤ (spent xs steps:ℝ)/10^24 := by
  obtain ⟨hl,hn,hs,ha,_⟩ := hp
  have hs' : 72 ≤ steps := by decide +kernel
  have he (i : ℕ) (hi : i ∈ range 72) :
      debit d i ≤ ((recordAt xs i).cap:ℝ)/10^24 := by
    have h72 := mem_range.mp hi
    have hr := h72.trans_le hs'
    exact (bill_upper hd hr (controls ((unit_iff ..).mp (ht i h72)))).trans
      (exact_payment hd hl (i+1) (schedule.2.2 i hr).2.2.2.2.1 (recordAt xs i) (hs i hr)
        (member ha i (hr.trans_le hn)))
  refine (sum_le_sum he).trans ?_
  rw [← sum_div,spent_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (range_mono hs') (fun _ _ _ => Nat.cast_nonneg _))
    (by positivity)

theorem transferred {d : Datum} {xs : List NoiseRaw.Row} (hd : validCell d)
    (hp : Receipts d xs) (hb : room d xs) (ht : Short xs) : Budget d := by
  have h : (spent xs steps:ℝ) + (3446^2+885^2+400^2)*(10:ℝ)^12 ≤
      (d.sigma:ℝ)^2 * 10^12 := by exact_mod_cast (show _ ≤ _ from hb)
  have e72 : debit d 72 ≤ ((3446:ℝ)/10^6)^2 := by
    have h' := late_bill hd (by decide : 72 < steps) le_rfl
    rw [show quota 72 = 3446 by decide,Nat.cast_ofNat] at h'
    exact h'
  have e73 : debit d 73 ≤ ((885:ℝ)/10^6)^2 := by
    have h' := late_bill hd (by decide : 73 < steps) (by decide)
    rw [show quota 73 = 885 by decide,Nat.cast_ofNat] at h'
    exact h'
  have e74 : debit d 74 ≤ ((400:ℝ)/10^6)^2 := by
    have h' := late_bill hd (by decide : 74 < steps) (by decide)
    rw [show quota 74 = 400 by decide,Nat.cast_ofNat] at h'
    exact h'
  change (∑ i ∈ range (72+1+1+1), debit d i) ≤ d.variance
  rw [sum_range_succ,sum_range_succ,sum_range_succ,Datum.variance]
  linarith only [early hd hp ht,e72,e73,e74,h]

#print axioms early
#print axioms transferred
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
end
