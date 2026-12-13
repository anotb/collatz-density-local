module

public import Level.Descent.Crossings.Extract

/-! An upper bound on the mass of the entire region of possible observations. -/

@[expose] public section
namespace CollatzLocal.Line
open CollatzLocal.Descent hiding weight span
open Finset CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

variable {Y t k P : ℕ} {U : Finset ℕ}

theorem lift_gate (big : 2 ^ 40 ≤ k) (base : 2 ^ (4 * k ^ 2) ≤ Y) (hy : Y ≤ foot k t)
    (he : U.card * k ^ 16 ≤ Y) (high : 3 * gate k t ≤ P) :
    observe 1 k (k ^ 2) (6 * P) (mask Y U (cross (gate k t))) ≤
      15000000 / ((k ^ 2 : ℕ) : ℝ) := by
  have hg : 0 < gate k 0 := gate_pos ..
  have h0 : 3 * gate k 0 ≤ Y := by
    refine le_trans ?_ ((gate_small big).trans base)
    have := Nat.le_mul_of_pos_left (3 * gate k 0) (show 0 < 2 ^ (4 * k) by positivity)
    omega
  let s := Nat.log 3 (Y / (3 * gate k 0))
  have h1 : 0 < 3 * gate k 0 := by omega
  have h2 : 0 < Y / (3 * gate k 0) := Nat.div_pos h0 h1
  have lo : 3 ^ s * (3 * gate k 0) ≤ Y :=
    (Nat.le_div_iff_mul_le h1).mp (Nat.pow_log_le_self _ h2.ne')
  have hi : Y < 3 ^ (s + 1) * (3 * gate k 0) :=
    (Nat.div_lt_iff_lt_mul h1).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have hl : 3 * gate k s ≤ Y := by rwa [gate_eq k s, Nat.mul_left_comm]
  have hu : Y ≤ 9 * gate k s := by
    rw [gate_eq k s]
    exact hi.le.trans_eq (by rw [pow_succ']; ring)
  have st : s ≤ t := by
    have hst : gate k s ≤ gate k t := (by omega : gate k s ≤ Y).trans (hy.trans (gate_ge ..))
    rw [gate_eq k s, gate_eq k t] at hst
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (3: ℕ))).mp
      (Nat.le_of_mul_le_mul_right hst hg)
  have hg' : gate k t = 3 ^ (t - s) * gate k s := by
    rw [gate_eq k t, gate_eq k s, ← mul_assoc, ← pow_add, Nat.sub_add_cancel st]
  rw [hg'] at high ⊢
  have hd := (pow_dvd_pow 3 (by omega : k ^ 2 ≤ k ^ 2 + s + 1)).trans (gate_period k s)
  exact raised (gate_pos k s) hl hu hd high big le_rfl (by rwa [← pow_mul])

private theorem account {K : ℝ} (h : 2 ^ 40 ≤ K) :
    128 * K * (15000000 / K ^ 2 + 2 * (128 * K) * (1700000 / (K ^ 2) ^ 2)) +
        2 * (128 * K) * (2000 / (K ^ 2) ^ 2) + (8 * K + 4) * (1500000 / K ^ 2) ≤ 2 ^ 32 / K := by
  have h0 : 0 < K := by linarith
  field_simp
  linarith only [h, mul_le_mul_of_nonneg_right h h0.le, sq_nonneg K]

open Classical in
theorem zone_miss (big : 2 ^ 40 ≤ k) (base : 2 ^ (4 * k ^ 2) ≤ Y) (hy : Y ≤ foot k t)
    (he : U.card * k ^ 16 ≤ Y) :
    ∑ x ∈ (zone k t).filter (Miss Y U), weight 1 k k x ≤ 2 ^ 32 / (k : ℝ) := by
  let a := foot k t
  let B := 1
  let h := 128 * k
  let n := k ^ 2
  let P := cover a h
  have ge : gate k t = 2 ^ h * a := rfl
  have ha : 0 < a := foot_pos ..
  have hg : 0 < gate k t := gate_pos ..
  have high : 3 * gate k t ≤ P := by
    unfold P cover
    rw [ge, Nat.mul_left_comm 3 (2 ^ h)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : 3 ^ n ∣ a := pow_dvd_pow _ (by omega : k ^ 2 ≤ k ^ 2 + t + 1)
  have hn : k ≤ n := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) k
  have hp : 92000 ≤ k := by omega
  have hc := lift_gate big base hy he high
  have hf := mask_stack (E := U) ha hy
    (show 2 ^ (2 * h) * (3 * a) ≤ P from le_rfl) hd big le_rfl (le_refl h)
  have hz := masked_mass ha big hd Y U
  let E := fun x => |rho k x - rho n x| / (x : ℝ)
  have hz' : ∑ x ∈ zone k t, E x ≤ (span k : ℝ) * (1500000 / (k : ℝ) ^ 2) := by
    apply octave_sum (dvd_mul_of_dvd_right ((pow_dvd_pow 3
      (show k ^ 2 ≤ k ^ 2 + t + 1 by omega)).trans (gate_period k t)) 3) (f := E)
    exact fun b hb hd' => trit_octave (by omega) hd' hp hn
  have hchange : ∑ x ∈ (zone k t).filter (Miss Y U), weight B k k x ≤
      (∑ x ∈ zone k t, (if Miss Y U x then weight B k n x else 0)) + ∑ x ∈ zone k t, E x := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases hq : Miss Y U x
    case neg =>
      rw [ite_eq_right hq, ite_eq_right hq, zero_add]
      unfold E
      positivity
    rw [ite_eq_left hq, ite_eq_left hq]
    rw [add_comm, ← sub_le_iff_le_add, weight, weight, ← sub_mul]
    unfold E
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg x)
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (shade_nn B k x)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (shade_le B k x))
  refine hchange.trans ((add_le_add (hz.trans (add_le_add_left (hf.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hc _) (Nat.cast_nonneg h))) _)) hz').trans ?_)
  unfold h span n
  push_cast
  exact account (by exact_mod_cast big)

end CollatzLocal.Line
end
