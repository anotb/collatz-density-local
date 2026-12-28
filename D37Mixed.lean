module
public import D37MixedLedger
public import D37RestartClock

/-! Pass from the widened calendar at date 25 to the original power ledger
at date 67. All constants refer to the same active normalization. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Mixed
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five
open Active (d d_le curQ nextQ look look_le law law_anti q_look cur_le_next tails)
open Restart
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {A : Finset BWord} {α : BWord → ℝ} {t q j : ℕ}

private theorem remove_window {g k a : ResidueGroup q → ℝ}
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 0.376) (h : ∀ x, g x ≤ k x) :
    |residueAvg q (fun x => a x * k x) - residueAvg q (fun x => a x * g x)| ≤
      0.376 * (residueAvg q k - residueAvg q g) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (residueAvg_mono (fun x =>
    mul_le_mul_of_nonneg_left (h x) (ha x).1))), ← residueAvg_sub, ← residueAvg_sub]
  refine (residueAvg_mono (g := fun x => 0.376 * (k x - g x)) ?_).trans_eq ?_
  · intro x
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (ha x).2 (sub_nonneg.mpr (h x))
  · rw [residueAvg_def, residueAvg_def, ← mul_sum, mul_left_comm]

private noncomputable def omitted (j : ℕ) : ℝ :=
  0.376 * (∑ S ∈ span j,
    (bmass (tails j (look j) S) - bmass (tails j (1 + look (j+1)) S)))

private theorem deletion_span (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t)
    (hs : 25 ≤ j) (hj : j < 256) :
    |(∑ S ∈ span j, residueAvg (nextQ j) (fun x =>
      hist A α t j (nextQ j) S x * law j (look j) (nextQ j) S x)) -
      (M A α t (j+1) + drops A α t j)| ≤ omitted j := by
  have hlo : look j ≤ 1 + look (j+1) := by unfold look; omega
  have hhi : 1 + look (j+1) ≤ 3 := by have := look_le (j+1); omega
  have hq : d (j + (1 + look (j+1))) - d j ≤ nextQ j :=
    Nat.sub_le_sub_right (d_le (j := j+4) (by omega) (by omega)) _
  have h₀ : j + (1 + look (j+1)) ≤ 259 := by omega
  have h₁ : j + look j ≤ 259 := by omega
  rw [M_next_hist_span hA α t hs hj, ← sum_sub_distrib, omitted, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
  have hh (x : ResidueGroup (nextQ j)) : 0 ≤ hist A α t j (nextQ j) S x ∧
      hist A α t j (nextQ j) S x ≤ 0.376 :=
    ⟨hist_nonneg hα hj.le _ _ S x, hist_cap hA hα ht hj le_rfl S x⟩
  have h := remove_window hh (law_anti hlo h₀ hq S)
  rwa [law_mean h₁ ((q_look hj.le).trans (cur_le_next hj)), law_mean h₀ hq] at h

private theorem prices_span (hj : j < 67) :
    ∃ E b : ℝ, (∀ S, BandBound (curQ j) (nextQ j) (law j (look j) (nextQ j) S) E (2*b)) ∧
    √(0.376 * (span j).card * E) ≤ coeff j ∧
    0.376 * (span j).card * b + omitted j ≤ fixed j := by
  by_cases ho : j = 25
  · subst j
    have h₁ : coeff 25 = 0.036 := by norm_num [coeff,e]
    have h₂ : fixed 25 = 0.0326 := by norm_num [fixed,f]
    rw [omitted,span_start,h₁,h₂]
    obtain ⟨E,b,he,hc,hr⟩ := widened_prices
    exact ⟨E,b,he,hc,(add_le_add_right widened_debit _).trans hr⟩
  have h₁ : coeff j = Relax.Scalar.coeff j := by rw [coeff,Relax.Scalar.coeff,e,ite_eq_right ho]
  have h₂ : fixed j = Relax.Scalar.fixed j := by rw [fixed,Relax.Scalar.fixed,f,ite_eq_right ho]
  rw [omitted,span_old ho,h₁,h₂]
  obtain ⟨E,b,he,hc,hr⟩ := prices hj
  exact ⟨E,b,he,hc,(add_le_add_right (window_debit (by omega : j < 256)) _).trans hr⟩

theorem transport (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α) (ht : 1 ≤ t) :
    Transport (total A α t) (B A α t) := by
  refine ⟨fun i hi hu => delay_total hA hα hm t hi (by omega),?_⟩
  intro i hi hu
  obtain ⟨E,b,he,hc,hr⟩ := prices_span hu
  have hj : i < 256 := by omega
  have hd := deletion_span hA hα ht hi hj
  rw [total_diff]
  refine error_step (cur_le_next hj) (fun S _ x =>
    ⟨hist_nonneg hα hj.le t (nextQ i) S x, hist_cap hA hα ht hj le_rfl S x⟩)
    (fun S _ => he S) (B_hist_span hA α t hj.le (nextQ i)) (M_hist_span hA α t hj)
    ?_ hc ((add_le_add_right hd _).trans hr)
  rw [sub_sub_cancel]

theorem restart67 (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α) (ht : 1 ≤ t)
    (h : Entry (total A α t) (B A α t)) :
    (ForecastPower.lower 67 ≤ total A α t 67 ∧
      ∀ i, 64 ≤ i → i < 67 →
        total A α t i * ForecastPower.lower 67 ≤ total A α t 67 * ForecastPower.lower i) ∧
    (total A α t 67 ≤ ForecastPower.upper 67 ∧
      ∀ i, 67 ≤ i → i < 70 → B A α t i ≤ 100) := by
  have p := transport hA hα hm ht
  exact ⟨p.lower h,p.upper h⟩

#print axioms prices_span
#print axioms transport
#print axioms restart67
end CollatzLocal.Narrow.DensityRoute.Port.Mixed
end
