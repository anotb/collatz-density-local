module
public import FanTideDefs
public import FanTideWindowDefs
import FanGroup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditioning a signed bit prediction on a trit address

The sign of the observed digit has conditional mean equal to the corresponding
binary bias. When the prediction uses only the binary prefix, a trit-dependent
weight brings in a second bias computed within the trit class.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Finset Forecast
set_option maxHeartbeats 1400000

/-- Average first within each trit class, with the original class frequencies. -/
theorem avg_trit_classes (A : Finset ℕ) (R : ℕ) (f : ℕ → ℕ → ℝ) :
    avg A (fun x => f (x%3^R) x) =
    avg A (fun x => avg (tritClass A R (x%3^R)) (f (x%3^R))) := by
  have hm : ∀ x ∈ A, x%3^R ∈ range (3^R) :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [avg,avg]
  congr 1
  rw [← sum_fiberwise_of_maps_to hm,← sum_fiberwise_of_maps_to hm
    (fun x => avg (tritClass A R (x%3^R)) (f (x%3^R)))]
  refine sum_congr rfl fun j _ => ?_
  let S := tritClass A R j
  calc
    _ = ∑ x ∈ S, f j x := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    _ = ∑ _x ∈ S, avg S (f j) := by
      rcases S.eq_empty_or_nonempty with hs | hs
      · simp [hs]
      have hc : (S.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
      rw [sum_const,nsmul_eq_mul,avg,mul_div_cancel₀ _ hc]
    _ = _ := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]

private theorem avg_signed_on (A B : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) (m : ℝ) :
    avg B (fun x => Read.signedBias A r x i * m) =
    avg B (fun x => m * bias A r i (r x%2^i) * bias B r i (r x%2^i)) := by
  let f (p : ℕ) (d : Bool) := Look.sg d * bias A r i p * m
  refine (Look.avg_digit B r i f).trans ?_
  apply congrArg (avg B)
  funext x
  simp only [f,Look.expBit,Look.probBit,Look.sg,Bool.false_eq_true,ite_false,ite_true]
  ring

/-- Exact projection onto the joint observation. -/
theorem avg_signed_mul (A : Finset ℕ) (r : ℕ → ℕ) (R i : ℕ) (M : ℕ → ℝ) :
    avg A (fun x => Read.signedBias A r x i * M (x%3^R)) =
    avg A (fun x => M (x%3^R) * bias A r i (r x%2^i) *
      bias (tritClass A R (x%3^R)) r i (r x%2^i)) := by
  refine (avg_trit_classes A R (fun j x => Read.signedBias A r x i * M j)).trans ?_
  refine Eq.trans ?_ (avg_trit_classes A R (fun j x => M j * bias A r i (r x%2^i) *
    bias (tritClass A R j) r i (r x%2^i))).symm
  apply congrArg (avg A)
  funext x
  exact avg_signed_on A _ r i _

theorem avg_signed_mul_le (A : Finset ℕ) (r : ℕ → ℕ) (R i : ℕ) (M : ℕ → ℝ)
    {δ : ℝ} (hM : ∀ x ∈ A, |M (x%3^R)| ≤ δ) :
    avg A (fun x => Read.signedBias A r x i * M (x%3^R)) ≤
    avg A (fun x => δ * |bias A r i (r x%2^i)| *
      |bias (tritClass A R (x%3^R)) r i (r x%2^i)|) := by
  rw [avg_signed_mul,avg,avg]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x hx => ?_) (Nat.cast_nonneg _)
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM x hx) (abs_nonneg _)) (abs_nonneg _)

theorem avg_entropy_observed (A : Finset ℕ) (r : ℕ → ℕ) (R i : ℕ) :
    avg A (fun x => entropyBit (bias (tritClass A R (x%3^R)) r i (r x%2^i))) =
    observedBits A r R i :=
  avg_trit_classes A R (fun j x => entropyBit (bias (tritClass A R j) r i (r x%2^i)))

theorem avg_signed_sq (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) :
    avg A (fun x => Read.signedBias A r x i) =
    avg A (fun x => bias A r i (r x%2^i) ^ 2) := by
  simpa only [one_mul,mul_one,pow_two] using avg_signed_on A A r i 1

#print axioms avg_trit_classes
#print axioms avg_signed_mul
#print axioms avg_signed_mul_le
#print axioms avg_entropy_observed
#print axioms avg_signed_sq
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
