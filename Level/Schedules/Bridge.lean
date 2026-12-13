module

public import Level.Credit.Meet
public import Level.Schedules.Route
public import Level.Family.Height
public import Level.Family.Columns
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reaching a dense set from an entire layer of the inverse tree

The starting point u of the last route can be as large as 3^n.
Its extra n-q trits cancel against the n-q odd steps in the route,
leaving only the initial precision q in the upper height bound.
-/

@[expose] public section
namespace FourRoute.Wide

open FourRoute.Ten
open Finset
open CollatzLocal.Gate

private theorem pow_three {q m : ℕ} (h : (q : ℝ) * Real.log 3 ≤ (m : ℝ) * Real.log 2) :
    3 ^ q ≤ 2 ^ m := by
  have he : (3 : ℝ) ^ q ≤ 2 ^ m := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rwa [Real.log_pow, Real.log_pow]
  exact_mod_cast he

theorem short_top {n q m E u t M : ℕ} (hq : q ≤ n) (hu : u < 3 ^ n)
    (ht : Trace u t (n - q) E) (hM : E + m = M)
    (h : (q : ℝ) * Real.log 3 ≤ (m : ℝ) * Real.log 2) :
    t ≤ 2 ^ M * 1 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 ^ (n - q) by positivity)
  calc
    _ ≤ 2 ^ E * u := trace_three ht
    _ ≤ 2 ^ E * 3 ^ n := Nat.mul_le_mul_left _ hu.le
    _ = 3 ^ (n - q) * (2 ^ E * 3 ^ q) := by
      rw [Nat.mul_left_comm, ← pow_add, Nat.sub_add_cancel hq]
    _ ≤ 3 ^ (n - q) * (2 ^ E * 2 ^ m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_three h))
    _ = _ := by rw [← pow_add, hM, mul_one]

private theorem short_low {r E u t : ℕ} (hu : 0 < u) (h : Trace u t r E)
    (he : 861266919 + 2 * r ≤ E) : 861266919 ≤ Real.logb 2 t := by
  have hl : 2 ^ (E - 2 * r) ≤ t :=
    (Nat.le_mul_of_pos_right _ hu).trans (h.lower (by omega))
  have hl' : (2 : ℝ) ^ (E - 2 * r) ≤ t := by exact_mod_cast hl
  have lo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hl'
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at lo
  exact le_trans (by exact_mod_cast (show 861266919 ≤ E - 2 * r by omega)) lo

/-- A single depth supplies many different vertices. Each has its own
trace, with the same height and odd-step allowances for every trace. -/
theorem access {q n e : ℕ} {G : ℕ → Prop} (hq : q = 99652)
    (hn : n = 1336091) (he : e = 863739796)
    (h : BadReal q G n e (240793464065 / 1000000)) :
    ∃ (U : Finset ℕ) (j : ℕ), 2 ^ (1770334 : ℕ) ≤ U.card ∧
      ∀ u ∈ U, collatzAccel^[j] u = 5 ∧
        ∃ t r E : ℕ, Trace 1 t r E ∧ r ≤ 43991351 ∧ 2 * r ≤ E ∧
          861266919 ≤ Real.logb 2 t ∧ t ≤ 2 ^ (863897742 : ℕ) * 1 ∧
          G t ∧ (Odd t → collatzAccel^[n - q] t = u) := by
  obtain ⟨j, hj, U, hU, hbig, hne, hw⟩ := Credit.intersect_gain (by omega : 10000 ≤ n)
    (by rw [hn]; push_cast; linarith only [Real.log_three_lt_d9] :
      (1 - 209 / 250) * (n : ℝ) * Real.log 3 + 18 ≤ (240793464065 / 1000000)) h
  refine ⟨U, j, Credit.save_gain ?_ hbig hne, ?_⟩
  · rw [hn]
    push_cast
    linarith only [Real.log_three_gt_d9, Real.log_two_lt_d9]
  intro u hu
  obtain ⟨hx, ho, _, A, hA⟩ := Tree.mem_layer.mp (hU hu)
  obtain ⟨t, ht, hg⟩ := hw u hu u ho.pos (Int.ModEq.refl _)
  refine ⟨hA.accel ⟨2, rfl⟩ ho, t, _, _,
    (CollatzLocal.Family.five_path.trans hA).trans ht, by omega, by omega,
    short_low ho.pos ht (by omega), ?_, hg, ht.accel ho⟩
  apply short_top (q := q) (m := 157945) (by omega) hx ht (by omega)
  rw [hq]
  push_cast
  linarith only [Real.log_three_lt_d9, Real.log_two_gt_d9]

theorem from_one {q : ℕ} (hq : q = 99652)
    (S : Finset (ZMod (3 ^ q))) (hd : 3 ^ q ≤ 2 ^ 30 * S.card) :
    ∃ (U : Finset ℕ) (j : ℕ), 2 ^ (1770334 : ℕ) ≤ U.card ∧
      ∀ u ∈ U, collatzAccel^[j] u = 5 ∧
        ∃ t r E : ℕ, Trace 1 t r E ∧ r ≤ 43991351 ∧ 2 * r ≤ E ∧
          861266919 ≤ Real.logb 2 t ∧ t ≤ 2 ^ (863897742 : ℕ) * 1 ∧
          (Odd t ∧ (t : ZMod (3 ^ q)) ∈ S) ∧ (Odd t → collatzAccel^[1336091 - q] t = u) :=
  access hq rfl rfl (mostly hq S hd)

end FourRoute.Wide
end
