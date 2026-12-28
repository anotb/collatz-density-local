module
public import D37NoiseCodes
public import D37NoiseHead

/-! The two millionth-resolution upper profiles. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime Calendar.Digits
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 7000

def validCell (d : Datum) : Prop :=
  d.h = 616 ∧ d.pin = 1 ∧ 188 ≤ d.lo ∧ d.hi ≤ 314

theorem covers {j : ℕ} (hj : j = 20 ∨ j = 21) : validCell (datum j) := by
  unfold validCell
  rcases hj with h|h <;> rw [h] <;> decide +kernel

theorem scale_bound {x y : ℕ} (h : 10^9 * 3^38 * x ≤ 751 * y * 2^551) :
    unit131 * (x:ℝ) / 2^485 ≤ 751*(y:ℝ)/10^9 := by
  have h' : (10:ℝ)^9*3^38*(x:ℝ) ≤ 751*(y:ℝ)*2^551 := by exact_mod_cast h
  rw [Price.unit_eq,Price.U]
  push_cast
  linarith only [h']

theorem cell_code {d : Datum} (hd : validCell d) {k : ℕ} (hk : k ∈ Icc d.lo d.hi) :
    d.cell k ≤ 751*(code k:ℝ)/10^9 ∧ code k ≤ 10^6 := by
  obtain ⟨hh,hp,hl,hu⟩ := hd
  rw [mem_Icc] at hk
  have h1 : 39 ≤ k := by omega
  have h2 : k < 315 := by omega
  have h3 : 188 ≤ k := by omega
  have h4 : k-188 < 127 := by omega
  have hc := codes (k-188) h4
  dsimp only at hc
  rw [Nat.sub_add_cancel h3] at hc
  have h5 := scale_bound hc.2
  rw [register_eq h2] at h5
  have he : d.origin = center := by rw [Datum.origin,ite_eq_left hp]
  exact ⟨(price_upper he hh h1).trans h5,hc.1⟩

#print axioms cell_code
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
