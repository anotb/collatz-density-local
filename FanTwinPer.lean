module
public import FanTwinAccess
public import FanTwinStake
import all FanTideLiftCharge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Per-bit costs after averaging the previous binary forecast. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

variable {A : Finset ℕ} {i j J R : ℕ} {h L fee : ℝ}
local notation "δ" => (1039/100000:ℝ)

def potential (A : Finset ℕ) (r : ℕ → ℕ) (i : ℕ) := avg A (drift A r (i-1))

theorem potential_bounds (hA : A.Nonempty) (r : ℕ → ℕ) (i : ℕ) :
    0 ≤ potential A r i ∧ potential A r i ≤ 14/3000 := by
  constructor
  · rw [← avg_const hA 0]
    exact avg_mono fun x _ => by unfold drift; positivity
  · change avg _ _ ≤ _
    refine (avg_mono (g:=fun _ => 14/3000) ?_).trans_eq (avg_const hA _)
    intro x _
    have hu : |z A r (i-1) x| ≤ 1 := abs_le.mpr (bias_bounds _ _ _ _)
    unfold drift
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hu 3]

private theorem cubic_avg (hA : A.Nonempty) (r : ℕ → ℕ) (i : ℕ) (hL : 0 < L)
    (hs : Cubic h L fee) :
    avg A (fun x => mainPoly (z A r (i+1) x)) +
      avg A (fun x => (radius A r i x)^2 / (2*L)) ≤
        h * bits A r (i+1) + fee := by

  let k := (2*L)⁻¹
  have hk : 0 ≤ k := by unfold k; positivity
  have hz := mul_le_mul_of_nonneg_left (radius_avg A r i) hk
  have ht :
      avg A (fun x => mainPoly (z A r (i+1) x) + k*(δ^2 * z A r (i+1) x ^ 2)) ≤
      avg A (fun x => h * entropyBit (z A r (i+1) x) + fee) := by
    apply avg_mono
    intro x _
    have h0 := hs (z A r (i+1) x) (abs_le.mpr (bias_bounds _ _ _ _))
    unfold mainPoly k
    rw [div_eq_mul_inv (δ^2)] at h0
    linarith only [h0]
  have he : ∀ x : ℕ, (radius A r i x)^2 / (2*L) = k*(radius A r i x)^2 :=
    fun x => by rw [div_eq_mul_inv,mul_comm]
  simp only [avg_add,avg_mul,avg_const hA] at ht
  simp only [he,avg_mul]
  change _ ≤ h*avg A (fun x => entropyBit (z A r (i+1) x)) + fee
  linarith only [ht,hz]

theorem per_plain (hA : A.Nonempty) (r : ℕ → ℕ) (hx : ∀ x ∈ A, x%3≠0)
    (hw : Warm) (hv : Valid) (hj : 71 ≤ j) (hi : 1 ≤ i)
    (hL : 0 < L) (hs : Cubic h L fee) :
    paid A r i j ≤ h * bits A r i + (fee+L/2) +
      (potential A r i - potential A r (i+1)) := by
  obtain ⟨i,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩

  refine (charge_adjacent (i:=i) r hx hw hv hj).trans ?_
  have h1 :
      avg A (fun x => sg (digit (r x) (i+1))*residual A r i j x) ≤
      avg A (fun x => radius A r i x ^ 2 / (2*L) + L/2) := by
    apply avg_mono
    intro x h
    apply plain_cost hL
    rw [abs_mul,sg_unit,one_mul]
    have hm := mult_bounds A r i x
    exact signal_bound hm.1 (hm.2.trans (by norm_num)) _ _ _ _ hw hv hj (hx x h)
  rw [avg_add,avg_const hA] at h1
  rw [avg_add,potential,potential,Nat.add_sub_cancel,Nat.add_sub_cancel]
  linarith only [h1,cubic_avg hA r i hL hs]

theorem per_group (hA : A.Nonempty) (r : ℕ → ℕ) (hx : ∀ x ∈ A, x%3≠0)
    (hw : Warm) (hv : Valid) (hj : 71 ≤ j)
    (hL : 0 < L) (hs : Cubic h L fee)
    (M : ℕ → Gale.View → ℝ) (hM : ∀ x v, |M (r x%2^(i+1)) v| ≤ radius A r i x)
    (hm : ∀ x, x%3 ≠ 0 → |residual A r i j x -
      mean maskLaw x J (fun w => M (r x % 2^(i+1)) (Gale.view R (x,w)))| ≤ δ * groupTail R j) :
    paid A r (i+1) j ≤ h * bits A r (i+1) + fee + δ * groupTail R j
      + L * joint maskLaw A J (fun a => stake r (i+1) L (M (r a.1 % 2^(i+1)) (Gale.view R a)) a.1)
      + (potential A r (i+1) - potential A r (i+2)) := by

  refine (charge_adjacent (i:=i) r hx hw hv hj).trans ?_
  let V := fun x => mean maskLaw x J (fun w =>
    stake r (i+1) L (M (r x % 2^(i+1)) (Gale.view R (x,w))) x)
  have h1 :
      avg A (fun x => sg (digit (r x) (i+1))*residual A r i j x) ≤
      avg A (fun x => radius A r i x ^ 2 / (2*L) + δ * groupTail R j + L * V x) := by
    apply avg_mono
    intro x hn
    exact stake_expected r (i+1) x J hL (fun w => M (r x % 2^(i+1)) (Gale.view R (x,w)))
      (fun w => hM x _) (hm x (hx x hn))
  rw [avg_add,avg_add,avg_const hA,avg_mul] at h1
  rw [avg_add]
  change _ ≤ h * bits A r (i+1) + fee + δ * groupTail R j + L * avg A V +
    (avg A (drift A r i) - avg A (drift A r (i+1)))
  linarith only [h1,cubic_avg hA r i hL hs]

end Twin

end Tide
#print axioms Tide.Twin.per_group
#print axioms Tide.Twin.per_plain
#print axioms Tide.Twin.potential_bounds
end CollatzLocal.TritCube.Path.Fan
end
end
