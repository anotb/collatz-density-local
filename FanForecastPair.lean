module
public import FanDecode
import Mathlib.Tactic.Ring

/-!
# Marginalizing the second guess of a two-bit block

The candidate weights include guesses with more marks than the remaining
rank. Even on those guesses a second singleton has the correct high bit,
since its numerator is multiplied by two.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Forecast
open Finset Prefix
set_option maxHeartbeats 1500000

private theorem lifted (k : ℕ) (u : List Bool) : raw k u ≡ offset k u [MOD 4] := by
  unfold raw
  split
  · have he : k+2-rank u = (k-rank u)+2 := by omega
    unfold offset
    rw [he, Nat.pow_add]
    have h3 : 1 ≡ 3^2 [MOD 4] := by decide
    simpa only [Nat.mul_one] using (h3.mul_left (3^(k-rank u))).mul_right (num u)
  · exact .rfl

private theorem small_rank {u : List Bool} (hu : u ∈ words 1) : rank u ≤ 1 := by
  have h1 : words 1 = {[false],[true]} := by decide +kernel
  rw [h1,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl <;> decide

private theorem pair_raw (k : ℕ) {u v : List Bool} (hu : u ∈ words 1) (hv : v ∈ words 1) :
    raw k (v ++ u) ≡ raw k u + 2 * raw (k-rank u) v [MOD 4] := by
  have hu' := small_rank hu
  have hv' := small_rank hv
  have he : (k+2-rank (v++u)) + rank v = k+2-rank u := by
    rw [append_rank]
    omega
  have hx : offset k (v++u) =
      offset k u + 2 * (3^(k+2-rank (v++u))*num v) := by
    unfold offset
    rw [append_num, (mem_words _ _).mp hu, Nat.pow_one, Nat.mul_add, ← Nat.mul_assoc _ (3^rank v),
      ← Nat.pow_add, he]
    ac_rfl
  have hp (a b : ℕ) : 3^a ≡ 3^b [MOD 2] := by
    have h : 3 ≡ 1 [MOD 2] := by decide
    simpa only [one_pow] using (h.pow a).trans (show 1^a ≡ 3^b [MOD 2] by simpa using (h.pow b).symm)
  refine (lifted k _).trans ?_
  rw [hx]
  refine (lifted k u).symm.add ?_
  have hr : 3^(k+2-rank (v++u))*num v ≡ raw (k-rank u) v [MOD 2] :=
    ((hp _ (k-rank u+2-rank v)).mul_right (num v)).trans
      ((lifted (k-rank u) v).symm.of_dvd (by decide : 2 ∣ 4))
  exact hr.mul_left' 2

private theorem pin_congr {n Z Z' : ℕ} (J : ℕ) (hz : Z ≡ Z' [MOD 2^n]) :
    pin n Z J = pin n Z' J := by
  have hr := Nat.mod_lt J (Nat.two_pow_pos n)
  unfold pin
  rw [show Z+2^n-J%2^n = Z+(2^n-J%2^n) by omega,
    show Z'+2^n-J%2^n = Z'+(2^n-J%2^n) by omega]
  exact hz.add_right _

theorem pair_slots (A : Finset ℕ) (r : ℕ → ℕ) (i k Z J : ℕ) {u v : List Bool}
    (hu : u ∈ words 1) (hv : v ∈ words 1) :
    slots A r (i+2) (nextZ i k Z (v ++ u)) J =
    slots A r (i+1+1) (nextZ (i+1) (k-rank u) (nextZ i k Z u) v) J := by
  have h := ((pair_raw k hu hv).mul_left' (2^i)).add_left Z
  rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc (2^i) 2, ← Nat.pow_succ] at h
  have hz : nextZ i k Z (v++u) ≡
      nextZ (i+1) (k-rank u) (nextZ i k Z u) v [MOD 2^(i+2)] := by
    rw [Nat.pow_add]
    exact h
  rw [slots,slots,pin_congr J hz]

private theorem pairs (f : List Bool → ℝ) :
    (∑ w ∈ words 2, f w) = ∑ u ∈ words 1, ∑ v ∈ words 1, f (v ++ u) := by
  have h1 : words 1 = {[false],[true]} := by decide +kernel
  have h2 : words 2 = {[false,false],[true,false],[false,true],[true,true]} := by decide +kernel
  rw [h1,h2]
  simp
  ac_rfl

theorem pair_pool (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (i k Z J : ℕ) :
    pool A r Q i 2 k Z J =
      2 * ∑ u ∈ words 1, qprod Q u *
        pool A r Q (i+1) 1 (k-rank u) (nextZ i k Z u) J := by
  rw [pool,pairs,mul_sum,mul_sum]
  refine sum_congr rfl ?_
  intro u hu
  rw [pool,mul_sum,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl ?_
  intro v hv
  rw [append_qprod,pair_slots A r i k Z J hu hv]
  ring

#print axioms pair_pool
end CollatzLocal.TritCube.Path.Fan.Forecast
end
end
