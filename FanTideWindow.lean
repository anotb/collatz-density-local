module
public import FanTideWindowCount
import all FanChainEntropy
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Run the prefix potential separately in each observed trit class.
At the left edge of a block the split costs at most R ln 3 per source.
At the right edge the remaining binary prefixes and trits together
give a residue of the code. The quotient count cancels that cost.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Finset Predict Forecast
set_option maxHeartbeats 1400000

variable {A : Finset ℕ} {r : ℕ → ℕ} {a b R i p l t : ℕ}

private theorem quota (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) :
    (∑ p ∈ range (2^i), Forecast.weight A r i p) = (A.card:ℝ) := by
  simpa using (Forecast.regroup A r i (fun _ => 1)).symm

private theorem running (A : Finset ℕ) (r : ℕ → ℕ) (a b : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Ico a b, bits A r i) * (A.card : ℝ) =
    Forecast.potential A r b - Forecast.potential A r a +
      ((b:ℝ)-a) * ((A.card:ℝ) * Real.log 2) := by
  rcases A.eq_empty_or_nonempty with he|hA
  · simp [he,Forecast.potential,Forecast.weight,cohort]
  have h (n : ℕ) : (∑ i ∈ range n, bits A r i) * (A.card:ℝ) =
      Forecast.potential A r n - Forecast.potential A r 0 +
      (n:ℝ)*((A.card:ℝ)*Real.log 2) := by
    rw [sum_mul]
    simp_rw [Forecast.cost hA r]
    rw [sum_add_distrib,sum_range_sub,sum_const,nsmul_eq_mul,card_range]
  have hb := h b
  rw [← sum_range_add_sum_Ico (bits A r) hab,add_mul,h a] at hb
  linarith only [hb]

private theorem split_mass (A : Finset ℕ) (r : ℕ → ℕ) (a R p : ℕ) :
    (∑ j ∈ range (3^R), Forecast.weight (tritClass A R j) r a p) =
      Forecast.weight A r a p := by
  have hm : ∀ x ∈ cohort A r a p, x%3^R ∈ range (3^R) :=
    fun x _ => mem_range.mpr (Nat.mod_lt x (Nat.pow_pos (by decide)))
  have he (j : ℕ) : cohort (tritClass A R j) r a p =
      (cohort A r a p).filter (fun x => x%3^R = j) := by
    ext x
    simp only [cohort,tritClass,mem_filter]
    tauto
  simpa only [Forecast.weight,he,sum_const,nsmul_eq_mul,mul_one] using
    sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))

private theorem split_log {c : ℝ} {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hs : (∑ j ∈ range (3^R), w j) = c) :
    c * Real.log c - c * Real.log ((3:ℝ)^R) ≤
      ∑ j ∈ range (3^R), w j * Real.log (w j) := by
  have hm : 0 < (3:ℝ)^R := by positivity
  have h (j : ℕ) (hj : j ∈ range (3^R)) :
      w j * Real.log c - w j * Real.log ((3:ℝ)^R) + w j - c / (3:ℝ)^R ≤
        w j * Real.log (w j) := by
    have hwc : w j ≤ c := hs ▸ single_le_sum (f:=w) (fun k _ => hw k) hj
    rcases (hw j).eq_or_lt with h0|hp
    · rw [← h0] at hwc ⊢
      simp [div_nonneg hwc hm.le]
    have hc : 0 < c := hp.trans_le hwc
    have hq := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < c/(3:ℝ)^R/w j by positivity)) hp.le
    rw [Real.log_div (by positivity) hp.ne', Real.log_div hc.ne' hm.ne',
      mul_sub (w j) (_ / w j),mul_div_cancel₀ _ hp.ne'] at hq
    linarith only [hq]
  have hh := sum_le_sum h
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,hs,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ hm.ne'] at hh
  linarith only [hh]

private def observed (A : Finset ℕ) (r : ℕ → ℕ) (R i : ℕ) : ℝ :=
  ∑ j ∈ range (3^R), Forecast.potential (tritClass A R j) r i

private theorem left_edge (A : Finset ℕ) (r : ℕ → ℕ) (a R : ℕ) :
    Forecast.potential A r a - (A.card:ℝ)*Real.log ((3:ℝ)^R) ≤ observed A r R a := by
  unfold observed Forecast.potential
  rw [← quota A r a, sum_mul,← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum (fun p _ => split_log (fun j => weight_nn _ _ _ _) (split_mass A r a R p))

private theorem observed_sum (A : Finset ℕ) (r : ℕ → ℕ) (a b R : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Ico a b, observedBits A r R i) * (A.card:ℝ) =
    observed A r R b - observed A r R a + ((b:ℝ)-a)*((A.card:ℝ)*Real.log 2) := by
  have hm : ∀ x ∈ A, x%3^R ∈ range (3^R) :=
    fun x _ => mem_range.mpr (Nat.mod_lt x (Nat.pow_pos (by decide)))
  have hc : (∑ j ∈ range (3^R), ((tritClass A R j).card:ℝ)) = (A.card:ℝ) := by
    simpa only [tritClass,sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
  have h (i : ℕ) : observedBits A r R i * (A.card:ℝ) =
      ∑ j ∈ range (3^R), bits (tritClass A R j) r i * ((tritClass A R j).card:ℝ) := by
    rcases A.eq_empty_or_nonempty with he|hne
    · simp [he,tritClass]
    have hn : (A.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
    rw [observedBits,avg,div_mul_cancel₀ _ hn]
    simpa only [tritClass,sum_const,nsmul_eq_mul,mul_comm] using
      (sum_fiberwise_of_maps_to' hm (fun j => bits (tritClass A R j) r i)).symm
  rw [sum_mul]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← sum_mul,running _ _ a b hab]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hc]
  rfl

private theorem right_edge (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y)
    (ht : 3^l ≤ 2^t) (hR : R ≤ l) (hbt : b ≤ t) :
    observed A (code l t) R b ≤ (A.card:ℝ) * Real.log (1+(2:ℝ)^(t-b)/3^R) := by
  unfold observed Forecast.potential
  rw [sum_comm,← quota A (code l t) b,sum_mul]
  refine sum_le_sum fun p _ => ?_
  rw [← split_mass A (code l t) b R p,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rcases (weight_nn (tritClass A R j) (code l t) b p).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log h (window_count inj ht hR hbt j p)) h.le

private theorem exchange (hbt : b ≤ t) (R : ℕ) :
    Real.log (1+(2:ℝ)^(t-b)/3^R) + Real.log ((3:ℝ)^R) =
      ((t:ℝ)-b)*Real.log 2 + Real.log (1+(3:ℝ)^R/2^(t-b)) := by
  have h : Real.log ((2:ℝ)^(t-b)) = ((t:ℝ)-b)*Real.log 2 := by
    rw [Real.log_pow,Nat.cast_sub hbt]
  rw [← h,← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

theorem window_code (hA : A.Nonempty)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y)
    (ht : 3^l ≤ 2^t) (hR : R ≤ l) (hab : a ≤ b) (hbt : b ≤ t) :
    (∑ i ∈ Ico a b, observedBits A (code l t) R i) ≤
    (∑ i ∈ Ico a t, Forecast.bits A (code l t) i) + Real.log (1+(3:ℝ)^R/2^(t-b)) := by
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hr : ∀ x ∈ A, code l t x < 2^t :=
    fun _ _ => (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))).trans_le ht
  have hh := congrArg (fun w => (A.card:ℝ)*w) (exchange hbt R)
  apply (mul_le_mul_iff_left₀ hc).mp
  rw [observed_sum A _ a b R hab,add_mul,running A _ a t (hab.trans hbt),
    Forecast.terminal inj hr]
  linarith only [left_edge A (code l t) a R,right_edge inj ht hR hbt,hh]

theorem window (hA : A.Nonempty)
    (inj : ∀ x ∈ A, ∀ y ∈ A, x%3^l = y%3^l → x=y)
    (ht : 3^l ≤ 2^t) (hR : R ≤ l) (hab : a ≤ b) (hbt : b ≤ t) :
    (∑ i ∈ Ico a b, observedBits A (code l t) R i) ≤
    (∑ i ∈ Ico a t, Forecast.bits A (code l t) i) + Real.log (1+(3:ℝ)^R/2^(t-b)) :=
  window_code hA (fun x hx y hy h => inj x hx y hy
    (Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow l t (by decide : Nat.Coprime 3 2))
      (show 2^t*x ≡ 2^t*y [MOD 3^l] from h))) ht hR hab hbt

#print axioms window_code
#print axioms window
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
