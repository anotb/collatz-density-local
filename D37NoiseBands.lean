module
public import D37NoiseRead
public import D37NoiseGuard

/-! Only squared fluctuations remain. The safety debit works for every
increasing choice of stopping dates and every increasing trit mesh. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 32768
set_option exponentiation.threshold 5000

def Bands (d : Datum) : Prop :=
  ∃ (r : ℕ) (q s : ℕ → ℕ),
    q 0 = d.q ∧ q r = 1560 ∧
    (∀ i < r, q i ≤ q (i+1)) ∧ (∀ i < r, s i ≤ s (i+1)) ∧
    ∑ i ∈ range r, bill q (fun j => live d (s j)) i ≤ d.variance

theorem charged {d : Datum} (hv : d.valid) (h : Bands d) :
    ∃ a b : ℝ, d.q ≤ 1560 ∧
    Account d.q 1560 (entire d) (entire d) a b ∧
    a ≤ d.variance ∧ b ≤ (d.error:ℝ)/10^9 := by
  obtain ⟨r,q,s,h0,hr,hq,hs,hb⟩ := h
  have hf := d.fee_ok hv
  obtain ⟨_,_,_,hd,_,hl,hl',ht,_⟩ := hv
  obtain ⟨hle,h⟩ := projected_chain q (fun j => live d (s j)) r (by omega) hq
    (fun i hi z => duration d (hs i hi) z)
  rw [h0,hr] at hle h
  have hst (i : ℕ) (hi : i ≤ r) : s 0 ≤ s i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (ih (by omega)).trans (hs i (by omega))
  have hc := corrected (l:=entire d) h (fun z => duration d (hst r le_rfl) z)
    (fun z => dominates d (s r) z)
  rw [sub_add_sub_cancel] at hc
  exact ⟨_,_,hle,hc,hb,(cost hl (by omega) (s 0)).trans hf⟩

theorem noise_of_bands {d : Datum} (hv : d.valid) (h : Bands d) : Noise d := by
  obtain ⟨a,b,hr,ha,hv',hb⟩ := charged hv h
  obtain ⟨_,_,_,_,_,hl,hl',ht,_⟩ := hv
  refine noise (by omega) hr ha hv' (hb.trans ?_)
  unfold Datum.reserve
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [Nat.cast_nonneg (α:=ℝ) d.error]

#print axioms charged
#print axioms noise_of_bands
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
