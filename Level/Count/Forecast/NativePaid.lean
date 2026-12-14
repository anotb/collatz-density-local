module

public import Level.Count.Forecast.NativeBridge
public import Level.Count.Forecast.NativeEnvelope

/-!
# Discharging each witnessed interval by its two endpoint records
-/

@[expose] public section
namespace CollatzLocal.Narrow.NativeSeed

open Finset NativeGrid CollatzPosDens.Level.FixedTime

variable {D : Data} {i a : ℕ}

private theorem primitive_point (ok : Verified D) {Y C : ℕ → ℕ}
    (pr : Primitive D Y C) (ha : contains D a i) :
    (∫ y in (0 : ℝ)..point a, panels D Y y) =
      (primitiveN D Y C a i : ℝ) / (2^75 * unit) := by
  obtain ⟨hi,hl,hr⟩ := ha
  have hh := unit_pos
  have hd : 0 < (32768 : ℝ) * unit := mul_pos (by norm_num) hh
  have hl' : (x D i : ℝ) * unit ≤ a := by exact_mod_cast hl
  have hr' : (a : ℝ) ≤ (x D (i+1) : ℝ) * unit := by exact_mod_cast hr
  have hu : node D i ≤ point a := by
    rw [point,node,div_le_div_iff₀ (by norm_num) hd]
    linarith only [hl']
  have hv : point a ≤ node D (i+1) := by
    rw [point,node,div_le_div_iff₀ hd (by norm_num)]
    linarith only [hr']
  rw [← intervalIntegral.integral_add_adjacent_intervals (panels_int D Y 0 (node D i))
    (panels_int D Y _ _), pr.integral ok hi.le, ok.partial Y hi hu hv,
    primitiveN, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hl, Nat.cast_mul,
    height, point, node]
  field_simp
  ring

private theorem net_eq (ok : Verified D) (t : ℕ) (ha : contains D a i) :
    net ok.tables t a =
      ((posN 41 t : ℝ) * primitiveN D (f D) (u D) a i -
       (negN 41 t : ℝ) * primitiveN D (h D) (v D) a i) /
        (denN 41 t * (2 : ℝ) ^ 75 * unit) := by
  have hf := panels_int D (f D) 0 (point a)
  have hh := panels_int D (h D) 0 (point a)
  have he : ok.tables.signed 41 t = fun y =>
      posR 41 t * panels D (f D) y - negR 41 t * panels D (h D) y :=
    funext (ok.signed_eq 41 t)
  rw [net, he]
  rw [intervalIntegral.integral_sub (hf.const_mul _) (hh.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    primitive_point ok ok.primF ha, primitive_point ok ok.primH ha, posR_eq, negR_eq]
  have hp := denN_pos 41 t
  have hu := unit_pos
  field_simp

theorem paid_le (ok : Verified D) {t c l r b : ℕ} (h : paid D t c l r b = true) :
    (b : ℝ) / 1000000000 ≤ (3 * 2^65 * 3^41) *
      (NativeReady.credit ok.tables 41 t (left t c) (right t c) / 2^t) := by
  simp only [paid, decide_eq_true_eq] at h
  exact bill_bound (t := t) (c := c) (b := b) (T := ok.tables)
    (net_eq ok t h.1) (net_eq ok t h.2.1) h.2.2

theorem witnessed_sum {S : Seeds} (ok : Verified D) (hr : CheckedReceipts S D 0 total) :
    NativePrep (family S) ∧ (tally S total : ℝ) / 1000000000 ≤
      (3 * 2^65 * 3^41 : ℝ) * bmass (nativeInitial (family S)) := by
  have s := checked_to_valid hr
  refine ⟨s.prep, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.income ok.ready) (by positivity))
  rw [tally_sum, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hq := hr i (Nat.zero_le i) (mem_range.mp hi)
  rw [receipt, Bool.and_eq_true] at hq
  exact paid_le ok hq.2

theorem witnessed {S : Seeds} (ok : Verified D) (hr : CheckedReceipts S D 0 total)
    (ht : 8200000000 ≤ tally S total) :
    ∃ P : Finset BWord, NativePrep P ∧
      8.2 ≤ (3 * 2^65 * 3^41 : ℝ) * bmass (nativeInitial P) := by
  obtain ⟨hp,hq⟩ := witnessed_sum ok hr
  have h : (8200000000 : ℝ) ≤ tally S total := by exact_mod_cast ht
  exact ⟨family S, hp, (show (8.2 : ℝ) ≤ (tally S total : ℝ) / 1000000000 by
    linarith only [h]).trans hq⟩

end CollatzLocal.Narrow.NativeSeed
end
