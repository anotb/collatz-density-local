module
public import FanChainDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Telescoping the entropy of a finite binary source

The potential is the sum of c ln c over prefix cohorts of size c.
The identity includes empty children and deterministic branches.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Forecast
open Finset Predict
set_option maxHeartbeats 1200000

variable {A : Finset ℕ} {r : ℕ → ℕ} {Q : Bool → ℝ}
  {i p l t : ℕ} {q : Kernel}

private theorem log_child {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    c * (2*x/c) * Real.log (2*x/c) =
      2*x * (Real.log 2 + Real.log x - Real.log c) := by
  rcases hx.eq_or_lt with hz|hp
  · rw [← hz]
    simp
  rw [mul_div_cancel₀ _ hc.ne', Real.log_div (by positivity) hc.ne',
    Real.log_mul (by norm_num) hp.ne']

private theorem fork {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = c) :
    c * entropyBit (a/c-b/c) = a*Real.log a + b*Real.log b - c*Real.log c + c*Real.log 2 := by
  rcases (show 0 ≤ c by linarith).eq_or_lt with hz|hp
  · rw [← hz, show a=0 by linarith, show b=0 by linarith]
    simp
  have h0 : 1 + (a/c-b/c) = 2*a/c := by field_simp; linarith
  have h1 : 1 - (a/c-b/c) = 2*b/c := by field_simp; linarith
  rw [entropyBit,h0,h1,← mul_div_assoc,mul_add,← mul_assoc,← mul_assoc,log_child ha hp,
    log_child hb hp,← h]
  ring

private def potential (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∑ p ∈ range (2^i), weight A r i p * Real.log (weight A r i p)

private theorem regroup (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ A, f (r x % 2^i)) = ∑ p ∈ range (2^i), weight A r i p * f p := by
  have h : ∀ x ∈ A, r x % 2^i ∈ range (2^i) :=
    fun x _ => mem_range.mpr (Nat.mod_lt (r x) (Nat.two_pow_pos i))
  simpa only [weight,cohort,sum_const,nsmul_eq_mul] using (sum_fiberwise_of_maps_to' h f).symm

private theorem next_potential (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) :
    potential A r (i+1) = ∑ p ∈ range (2^i),
      (weight A r (i+1) p * Real.log (weight A r (i+1) p) +
       weight A r (i+1) (p+2^i) * Real.log (weight A r (i+1) (p+2^i))) := by
  rw [potential,Nat.pow_succ,Nat.mul_two,sum_range_add,sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro p _
  rw [Nat.add_comm p]

private theorem cost (hA : A.Nonempty) (r : ℕ → ℕ) (i : ℕ) :
    bits A r i * (A.card:ℝ) =
      potential A r (i+1) - potential A r i + A.card * Real.log 2 := by
  have hpop : (∑ p ∈ range (2^i), weight A r i p) = (A.card:ℝ) := by
    simpa using (regroup A r i (fun _ => 1)).symm
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hA).ne'
  rw [bits,avg,div_mul_cancel₀ _ hc,regroup A r i (fun p => entropyBit (bias A r i p)),
    next_potential,potential,← hpop,sum_mul,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro p hp
  rw [bias_eq]
  exact fork (weight_nn _ _ _ _) (weight_nn _ _ _ _) (weight_children A r (mem_range.mp hp))

private theorem terminal (inj : ∀ x ∈ A, ∀ y ∈ A, r x = r y → x=y)
    (hr : ∀ x ∈ A, r x < 2^t) : potential A r t = 0 := by
  apply sum_eq_zero
  intro p _
  rcases (cohort A r t p).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [weight,he]
  have he : cohort A r t p = {x} := by
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      obtain ⟨hx',hxp⟩ := mem_filter.mp hx
      obtain ⟨hy',hyp⟩ := mem_filter.mp hy
      rw [Nat.mod_eq_of_lt (hr x hx')] at hxp
      rw [Nat.mod_eq_of_lt (hr y hy')] at hyp
      exact inj _ hy' _ hx' (hyp.trans hxp.symm)
    · rintro rfl
      exact hx
  simp [weight,he]

theorem bits_sum (hA : A.Nonempty) (inj : ∀ x ∈ A, ∀ y ∈ A, r x = r y → x=y)
    (hr : ∀ x ∈ A, r x < 2^t) :
    (∑ i ∈ range t, bits A r i) = ((t:ℝ)-lg A.card) * Real.log 2 := by
  have h0 : potential A r 0 = (A.card:ℝ)*Real.log A.card := by
    simp [potential,weight,cohort,Nat.mod_one]
  have hc : (A.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hA).ne'
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  apply mul_right_cancel₀ hc
  calc
    _ = ∑ i ∈ range t, (potential A r (i+1) - potential A r i + A.card * Real.log 2) := by
      rw [sum_mul]
      exact sum_congr rfl (fun _ _ => cost hA r _)
    _ = _ := by
      rw [sum_add_distrib,sum_range_sub,terminal inj hr,h0,sum_const,nsmul_eq_mul,card_range,lg]
      field_simp
      ring

#print axioms bits_sum
end CollatzLocal.TritCube.Path.Fan.Forecast
end
end
