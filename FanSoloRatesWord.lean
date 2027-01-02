module
public import FanSoloRatesDefs
public import FanSolo
public import FanGroup
public import FanWarmLetter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact price of a single date, for arbitrary letter weights and a general reverse law. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Solo
open Finset
open Look (sg probBit expBit)
set_option maxHeartbeats 1500000

variable {q : Kernel} {Q : Bool → ℝ} {A : Finset ℕ} {r : ℕ → ℕ}
  {p ρ h z : ℝ} {x i t j : ℕ} {δ : ℕ → ℝ}

private theorem mix (h0 : Q false = 1-p) (h1 : Q true = p)
    (hp : ρ = 1-2*p) (z : ℝ) (c : Bool) :
    2 * (Q false * probBit z (c ^^ false) + Q true * probBit z (c ^^ true)) =
      1 + ρ * sg c * z := by
  cases c <;> norm_num [h0,h1,hp,probBit,sg] <;> ring

private theorem two_terms (f : List Bool → ℝ) :
    ∑ v ∈ words 1, f v = f [false] + f [true] := by
  rw [show words 1 = {[false],[true]} by decide +kernel]
  simp

theorem D_one (h0 : Q false = 1-p) (h1 : Q true = p) (hp : ρ = 1-2*p)
    (r : ℕ → ℕ) (hx : x ∈ A) (i K : ℕ) (u : Bool) :
    D A r Q x i 1 K [u] =
      1 + sg (digit (r x) i) * sg u * ρ * Forecast.bias A r i (r x % 2^i) := by
  have hlt := Nat.mod_lt (r x) (Nat.two_pow_pos i)
  have hc : 0 < Forecast.weight A r i (r x % 2^i) := cohort_pos r hx i
  rw [D,two_terms,Nat.pow_one,← Look.bit_digit]
  simp only [Look.singleton_shift,Look.theta_bias hlt hc,qprod,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,pow_one]
  rw [mix h0 h1 hp,Look.sg_xor_digit]
  ring

theorem walk_step (q : Kernel) (f : ℕ → ℝ) (x i : ℕ) :
    mean q x i (fun w => f (walk x w)) = ((step q)^[i] f) x := by
  induction i generalizing x with
  | zero => simp [mean,words,prob,mass,walk]
  | succ i ih =>
    rw [mean_step,Function.iterate_succ_apply',step]
    simp only [walk,ih]

theorem mean_letter (hq : Fair q) (F : Bool → ℝ) (x i t : ℕ) (hi : i < t) :
    mean q x t (fun w => F (Look.Warm.letter i w)) =
      (1 - ((step q)^[i] (fun y => q y true)) x) * F false +
        ((step q)^[i] (fun y => q y true)) x * F true := by
  have ht : mean q x i (fun w => q (walk x w) false) +
      mean q x i (fun w => q (walk x w) true) = 1 := by
    rw [← expected_add]
    simp only [hq.total,expected_const hq]
  rw [Look.Warm.expectation hq F x i t hi]
  simp only [mul_comm _ (F false),mul_comm _ (F true),expected_add,expected_mul]
  rw [show mean q x i (fun w => q (walk x w) false) =
    1 - mean q x i (fun w => q (walk x w) true) by linarith only [ht],
    walk_step q (fun y => q y true)]

theorem single_mean (hq : Fair q) (h0 : Q false = 1-p) (h1 : Q true = p)
    (hp : ρ = 1-2*p) (r : ℕ → ℕ) (hx : x ∈ A) (hj : 1 ≤ j) (ht : j ≤ t) :
    mean q x t (fun w => Forecast.single A r Q t j (x,w)) * Real.log 2 =
      letter ρ (Forecast.bias A r (t-j) (r x % 2^(t-j)))
        (((step q)^[j-1] (fun y => q y true)) x) (digit (r x) (t-j)) := by
  let d := digit (r x) (t-j)
  let z := Forecast.bias A r (t-j) (r x % 2^(t-j))
  refine Eq.trans ?_ (mean_letter hq (price ρ z d) x (j-1) t (by omega))
  rw [mean,mean,sum_mul]
  refine sum_congr rfl ?_
  intro w hw
  have hl := (mem_words t w).mp hw
  have hs := Look.Warm.singleton (j-1) w (by omega)
  rw [Nat.sub_add_cancel hj] at hs
  rw [mul_assoc, Forecast.single, Forecast.dateD, hs, D_one h0 h1 hp r hx, lg]
  exact congrArg (prob q x w * ·)
    (div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne')

#print axioms D_one
#print axioms walk_step
#print axioms single_mean
end CollatzLocal.TritCube.Path.Fan.Solo
end
end
