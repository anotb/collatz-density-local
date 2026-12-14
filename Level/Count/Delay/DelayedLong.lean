module

public import Level.Count.Delay.DelayedTheory
public import Level.Count.Delay.DelayedDPSmall
public import Level.Count.Delay.DelayedDPMiddle
public import Level.Count.Delay.DelayedDPLarge
public import Level.Count.Shift.WalshPrice

/-!
# Packet cuts at all long skips

The admissible depth is bounded below by the centering inequality.
The same lower bound makes the sixteen-bit extension of the skip
admissible under the packet clock.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed
open Finset CollatzPosDens Five
noncomputable section

namespace Long

variable {s u d : ℕ} {a : ℤ} {x : ResidueGroup s}

theorem selected (hu : 300 ≤ u) (hv : u ≤ 831) :
    100 * 3 ^ depth u ≤ level u * 2 ^ u ∧
    delayWeight (depth u) * amount (graph (level u) (u + 16) (550 - depth u)) ≤ 0.999 := by
  have pick (q n : ℕ) (h : Completed q n) (hq : level u = q) (ht : u + 16 ≤ n) :
      100 * 3 ^ depth u ≤ level u * 2 ^ u ∧
      delayWeight (depth u) * amount (graph (level u) (u + 16) (550 - depth u)) ≤ 0.999 := by
    rw [hq]
    exact h.endpoint hu hv hq ht
  by_cases h : u = 300
  · exact pick _ _ paid225 (by rw [level, ite_eq_left h]) (by omega)
  by_cases h' : u = 301 ∨ u = 303 ∨ u = 306 ∨ u = 308 ∨ u = 311 ∨ u = 674
  · exact pick _ _ paid332 (by rw [level, ite_eq_right h, ite_eq_left h']) (by omega)
  exact pick _ _ paid600 (by rw [level, ite_eq_right h, ite_eq_right h']) (by omega)

theorem charge_bound (hd : 76 ≤ d) (hs : d ≤ s) (ht : s ≤ 525) (n : ℕ)
    (x : ResidueGroup s) :
    ∑ j ∈ range (n + 1), delayCharge x n j ≤ delayWeight d * mass n (900 - d) x := by
  rw [mass, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [ArcInteger.delayCharge_eq, mul_left_comm (delayWeight d)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  split
  · exact tariff hd hs ht (by assumption)
  exact mul_nonneg (delayWeight_pos _).le (price_pos _).le

theorem long_row (H : Fares) (hs : 41 ≤ s) (ht : s ≤ 525) (hu : 300 ≤ u)
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    ∃ n ≤ delayCut s, ∑ j ∈ range (n + 1),
      delayCharge (2 ^ u * (a : ResidueGroup s)) n j ≤ 0.999 := by
  have hy := Swap.s0_centered (by omega : 15 ≤ s) ha hb
  unfold Swap.s0 at hy
  have hd : depth u ≤ s := by unfold depth; omega
  have hd' : 76 ≤ depth u := by unfold depth; omega
  obtain ⟨hp, hv⟩ := selected hu (by omega)
  have hr : 100 * (3 : ℝ) ^ depth u ≤ level u * 2 ^ u := by exact_mod_cast hp
  have hq : 700 * (22 / 7) * (3 : ℝ) ^ depth u ≤ 22 * level u * 2 ^ u := by
    linarith only [hr]
  have ho := origin (u := u) H (by omega : depth u ≤ 550) (by unfold depth; omega)
    (x := 2 ^ u * (a : ResidueGroup s)) rfl ha (Marked.angle_le hb) hq
  refine ⟨u + 16, by unfold delayCut; omega, ?_⟩
  exact (charge_bound hd' hd ht _ _).trans
    ((mul_le_mul_of_nonneg_left ho (delayWeight_pos _).le).trans hv)

end Long
end
end CollatzLocal.Narrow.Delayed
end
