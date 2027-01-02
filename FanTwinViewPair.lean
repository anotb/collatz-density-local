module
public import FanTwinViewCore
public import FanTwinSeedBase

/-! The one-step and two-step probes at a common cutoff, including the
alternating rank sign in the two-step experiment. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

theorem pair_split {j : ℕ} (hj : 71 ≤ j) (f : Probe) (alt : Bool) (x : ℕ) :
    pair f alt j x = mean maskLaw x (j-71) (fun w =>
      (if alt then (-1:ℝ)^rank w else 1) * pair f alt 71 (walk x w)) := by
  conv_lhs =>
    rw [show j=j-71+71 by omega,pair,view_split x (j-71) 71
      (fun k z => (if alt then (-1:ℝ)^k else 1) * local2 f z)]
  apply congrArg (mean maskLaw x (j-71))
  funext v
  rw [pair,← expected_mul]
  apply congrArg (mean maskLaw (walk x v) 71)
  funext w
  cases alt <;> simp [pow_add,mul_assoc]

theorem moment_split {j : ℕ} (hj : 71 ≤ j) (x : ℕ) :
    moment 1 j x = mean maskLaw x (j-71) (fun w => moment 1 71 (walk x w)) := by
  rw [Solo.walk_step maskLaw (moment 1 71)]
  unfold moment
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel hj]

private theorem count (w : List Bool) : rank w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons e w ih =>
    have he : bit e ≤ 1 := by cases e <;> decide
    rw [rank,List.length_cons]
    omega

private theorem pair_low_n {n : ℕ} (hn : n ≤ 72) (F : ℝ → ℝ → ℝ → ℝ) (alt : Bool)
    {x y : ℕ} (hx : x%3 ≠ 0) (hy : y%3 ≠ 0) (h : x ≡ y [MOD 3^79]) :
    pair (observe F) alt n x = pair (observe F) alt n y := by
  have seed (a c : ℕ) (ha : a%3 ≠ 0) (hc : c%3 ≠ 0) (he : a ≡ c [MOD 3^7]) :
      local2 (observe F) a = local2 (observe F) c := by
    rw [← local2_mod2187 F a ha,← local2_mod2187 F c hc,show a%2187=c%2187 from he]
  unfold pair mean
  refine sum_congr rfl fun w hw => ?_
  have hr := (count w).trans_eq ((mem_words n w).mp hw)
  exact trit_pull (d:=7) (f:=fun z => (if alt then (-1:ℝ)^rank w else 1) *
      local2 (observe F) z) (by decide)
    (fun a c ha hc he => congrArg (_ * ·) (seed a c ha hc he)) w hx hy h (by omega)

theorem pair_low (F : ℝ → ℝ → ℝ → ℝ) (alt : Bool)
    {x y : ℕ} (hx : x%3 ≠ 0) (hy : y%3 ≠ 0) (h : x ≡ y [MOD 3^79]) :
    pair (observe F) alt 71 x = pair (observe F) alt 71 y :=
  pair_low_n (by decide : 71 ≤ 72) F alt hx hy h

theorem diagonal_low (alt : Bool)
    {x y : ℕ} (hx : x%3 ≠ 0) (hy : y%3 ≠ 0) (h : x ≡ y [MOD 3^79]) :
    pair diagonal alt 71 x = pair diagonal alt 71 y :=
  pair_low (fun a _ _ => a) alt hx hy h

theorem side_low (alt : Bool)
    {x y : ℕ} (hx : x%3 ≠ 0) (hy : y%3 ≠ 0) (h : x ≡ y [MOD 3^79]) :
    pair side alt 71 x = pair side alt 71 y :=
  pair_low (fun _ _ c => c) alt hx hy h

theorem moment_low79 {x y : ℕ} (hx : x%3 ≠ 0) (hy : y%3 ≠ 0) (h : x ≡ y [MOD 3^79]) :
    moment 1 71 x = moment 1 71 y :=
  moment_low 1 71 x y hx hy (h.of_dvd (Nat.pow_dvd_pow 3 (by decide)))

#print axioms pair_split
#print axioms moment_split
#print axioms pair_low
#print axioms diagonal_low
#print axioms side_low
#print axioms moment_low79
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
