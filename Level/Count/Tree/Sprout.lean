module

public import Level.Short.SproutSquareBranch
public import Level.Short.SproutSquareTable
import all Level.Short.SproutSquare

/-!
# A 13/25 growth exponent in every clock band

Group the inverse branches by their last predecessor as in the
square-root estimate. A unit residue modulo 27 gives each node a
weight. At every fork the sum of child weights discounted by the
13/25 powers of their growth factors covers the parent weight.
The finite comparison uses five trits to account for both divisions
by three in a possible pair.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset Sprout Sprout.Square

namespace SproutPrice

private def row : ℕ → ℕ
  | 1 => 10000 | 2 => 4767 | 4 => 6836 | 5 => 5192 | 7 => 4852 | 8 => 2523
  | 10 => 7454 | 11 => 8359 | 13 => 4401 | 14 => 6972 | 16 => 3613 | 17 => 3390
  | 19 => 9684 | 20 => 5453 | 22 => 6362 | 23 => 6750 | 25 => 4699 | 26 => 3278
  | _ => 0

private def wt (x : ℕ) := row (x % 27)

private def prices : ℕ → ℕ × ℕ
  | 2 => (861, 0) | 3 => (600, 741) | 4 => (418, 517) | 5 => (292, 360)
  | 6 => (203, 251) | 7 => (142, 175) | 8 => (99, 122) | 9 => (69, 85)
  | 10 => (48, 59) | 11 => (33, 41) | 12 => (23, 28) | 13 => (16, 20)
  | _ => (0, 0)

private def cost (e y : ℕ) :=
  (prices e).1 * wt y + if Extra e y then (prices e).2 * wt (2 * y / 3) else 0

private def atDigit (x e : ℕ) := cost e (2 ^ e * x % 243 / 3)

variable {x y e f N : ℕ}

private theorem weights (hu : ¬ 3 ∣ x) : 0 < wt x ∧ wt x ≤ 10000 := by
  have h : ∀ i : Fin 27, ¬ 3 ∣ i.val → 0 < row i.val ∧ row i.val ≤ 10000 := by
    decide +kernel
  exact h ⟨x % 27, Nat.mod_lt _ (by decide)⟩ (show ¬ 3 ∣ x % 27 by omega)

private theorem prices_le (hl : 2 ≤ e) (hu : e ≤ 13) :
    (2 ^ e) ^ 13 * (prices e).1 ^ 25 ≤ 3 ^ 13 * 1000 ^ 25 ∧
    (2 ^ (e + 1)) ^ 13 * (prices e).2 ^ 25 ≤ 9 ^ 13 * 1000 ^ 25 := by
  have h : ∀ i : Fin 14, 2 ≤ i.val →
      (2 ^ i.val) ^ 13 * (prices i.val).1 ^ 25 ≤ 3 ^ 13 * 1000 ^ 25 ∧
      (2 ^ (i.val + 1)) ^ 13 * (prices i.val).2 ^ 25 ≤ 9 ^ 13 * 1000 ^ 25 := by
    decide +kernel
  exact h ⟨e, by omega⟩ hl

private theorem digit_eq (s : Letter x e y) : atDigit (x % 243) e = cost e y := by
  have h : (3 * y + 1) % 243 / 3 = y % 81 := by
    rw [show 243 = 3 * 81 by decide, Nat.mod_mul_right_div_self,
      show (3 * y + 1) / 3 = y by omega]
  have he : Extra e (y % 81) ↔ Extra e y := by unfold Extra; omega
  rw [atDigit, Nat.mul_mod_mod, ← s.eqn, h]
  unfold cost wt
  rw [if_congr he rfl rfl, show y % 81 % 27 = y % 27 by omega,
    show 2 * (y % 81) / 3 % 27 = 2 * y / 3 % 27 by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
        show 3 * 27 = 81 by decide, Nat.mul_mod_mod]]

private theorem digit_ok (s : Letter x e y) (hu : ¬ 3 ∣ y) :
    2 ^ e * (x % 243) % 9 = 4 ∨ 2 ^ e * (x % 243) % 9 = 7 := by
  rw [Nat.mul_mod, show x % 243 % 9 = x % 9 by omega, ← Nat.mul_mod, ← s.eqn]
  omega

set_option maxHeartbeats 3000000 in
-- Test all pairs of ordered exponents against the 243 possible parent residues.
private theorem covered {a b : ℕ} (ha : Letter x e a) (hb : Letter x f b)
    (hef : e < f) (hf : f ≤ 7) (hua : ¬ 3 ∣ a) (hub : ¬ 3 ∣ b) :
    1000 * wt x ≤ cost e a + cost f b +
      cost (e + 6) (64 * a + 21) + cost (f + 6) (64 * b + 21) := by
  have check : ∀ i : Fin 243, ∀ j k : Fin 8, 2 ≤ j.val → j.val < k.val →
      (2 ^ j.val * i.val % 9 = 4 ∨ 2 ^ j.val * i.val % 9 = 7) →
      (2 ^ k.val * i.val % 9 = 4 ∨ 2 ^ k.val * i.val % 9 = 7) →
      1000 * wt i.val ≤ atDigit i.val j.val + atDigit i.val k.val +
        atDigit i.val (j.val + 6) + atDigit i.val (k.val + 6) := by decide +kernel
  have h : 1000 * wt (x % 243) ≤ atDigit (x % 243) e + atDigit (x % 243) f +
      atDigit (x % 243) (e + 6) + atDigit (x % 243) (f + 6) :=
    check ⟨x % 243, Nat.mod_lt _ (by decide)⟩ ⟨e, by omega⟩ ⟨f, by omega⟩
      ha.large hef (digit_ok ha hua) (digit_ok hb hub)
  have hw : wt (x % 243) = wt x := by unfold wt; rw [show x % 243 % 27 = x % 27 by omega]
  rwa [hw, digit_eq ha, digit_eq hb, digit_eq ha.shift, digit_eq hb.shift] at h

private theorem pay {C d q w a b : ℕ} (hd : 0 < d) (hy : 0 < wt y)
    (hs : d * y ≤ q * x) (hw : q ^ 13 * w ^ 25 ≤ d ^ 13 * 1000 ^ 25)
    (hc : N ^ 13 * wt y ^ 25 ≤ C * y ^ 13 * a ^ 25)
    (h : 1000 * wt x * a ≤ w * wt y * b) :
    N ^ 13 * wt x ^ 25 ≤ C * x ^ 13 * b ^ 25 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < d ^ 13 * 1000 ^ 25 * wt y ^ 25)
  calc
    _ = d ^ 13 * (N ^ 13 * wt y ^ 25) * (1000 * wt x) ^ 25 := by ring
    _ ≤ d ^ 13 * (C * y ^ 13 * a ^ 25) * (1000 * wt x) ^ 25 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
    _ = C * (d * y) ^ 13 * (1000 * wt x * a) ^ 25 := by ring
    _ ≤ C * (q * x) ^ 13 * (w * wt y * b) ^ 25 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 13))
        (Nat.pow_le_pow_left h 25)
    _ = q ^ 13 * w ^ 25 * (wt y ^ 25 * (C * x ^ 13 * b ^ 25)) := by ring
    _ ≤ d ^ 13 * 1000 ^ 25 * (wt y ^ 25 * (C * x ^ 13 * b ^ 25)) :=
      Nat.mul_le_mul_right _ hw
    _ = _ := by ring

private theorem from_side {C : ℕ} (s : Letter x e y) (hx : Paced x) (hy : ¬ 3 ∣ y)
    (he : e ≤ 13) (hN : 1398102 * x < N)
    (ih : ∀ z : ℕ, x < z → Paced z → ¬ 3 ∣ z → 2 ^ 9 * z ≤ N →
      N ^ 13 * wt z ^ 25 ≤ C * z ^ 13 * (branch N z).card ^ 25)
    (h : 1000 * wt x * (side N x y).card ≤ cost e y * (branch N x).card) :
    N ^ 13 * wt x ^ 25 ≤ C * x ^ 13 * (branch N x).card ^ 25 := by
  have hq : 3 * y ≤ 2 ^ e * x := (Nat.le_succ _).trans_eq s.eqn
  have hu := hq.trans (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) he))
  obtain ⟨h₁,h₂⟩ := prices_le s.large he
  by_cases hdir : 1000 * wt x * (branch N y).card ≤
      (prices e).1 * wt y * (branch N x).card
  · exact pay (by decide) (weights hy).1 hq h₁
      (ih y (s.grows hx.1) (hx.advance s) hy (by omega)) hdir
  have hex : Extra e y := by
    by_contra hn
    rw [cost, ite_eq_right hn, Nat.add_zero] at h
    exact hdir ((Nat.mul_le_mul_left _ (direct_count N s hx)).trans h)
  have hc := (Nat.mul_le_mul_left (1000 * wt x) (pair_count N s hx hex)).trans h
  rw [cost, ite_eq_left hex, Nat.add_mul, Nat.mul_add] at hc
  have hs : 9 * (2 * y / 3) ≤ 2 ^ (e + 1) * x := by rw [← s.pair_eqn hex]; omega
  exact pay (by decide) (weights hex.2.2).1 hs h₂
    (ih _ (s.pair_grows hx.1 hex) (hx.pair s hex) hex.2.2 (by omega)) (by omega)

-- The cutoff is the ceiling of 2^(9+13)/3, so both children at
-- exponent at most 13 meet the individual landing hypothesis.
private theorem tree (N k : ℕ) :
    ∀ x : ℕ, N ≤ x + k → Paced x → ¬ 3 ∣ x → 2 ^ 9 * x ≤ N →
      N ^ 13 * wt x ^ 25 ≤ (1398102 ^ 13 * 10000 ^ 25) * x ^ 13 *
        (branch N x).card ^ 25 := by
  induction k with
  | zero =>
    intro x hk hx _ hN
    have := hx.1
    omega
  | succ k ih =>
    intro x hk hx hu hN
    by_cases hstop : N ≤ 1398102 * x
    · calc
        _ ≤ (1398102 * x) ^ 13 * 10000 ^ 25 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hstop 13) (Nat.pow_le_pow_left (weights hu).2 25)
        _ = (1398102 ^ 13 * 10000 ^ 25) * x ^ 13 := by ring
        _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos (paced_pos hx hu hN) _)
    obtain ⟨e, f, a, b, ha, hb, hef, hf, hua, hub, _⟩ := weighted_fork hu
    have h₀ := ha.large
    have hcard := side_count N hx ha hb ha.shift hb.shift hef (by omega) (by omega)
    have child := fun z (hz : x < z) => ih z (by omega)
    rcases Sprout.Square.share hcard (covered ha hb hef hf hua hub) with h | h | h | h
    · exact from_side ha hx hua (by omega) (by omega) child h
    · exact from_side hb hx hub (by omega) (by omega) child h
    · exact from_side ha.shift hx (by omega) (by omega) (by omega) child h
    · exact from_side hb.shift hx (by omega) (by omega) (by omega) child h

set_option exponentiation.threshold 500 in
theorem start (N : ℕ) (h : 2 ^ 9 ≤ N) : N ^ 13 ≤ 2 ^ 320 * (Five.clockBand N).card ^ 25 := by
  by_cases hx : 2 ^ 9 * 5 ≤ N
  · have ht := tree N N 5 (by omega) paced_five (by decide) hx
    rw [show wt 5 = 5192 by decide] at ht
    apply Nat.le_of_mul_le_mul_right _ (by decide +kernel : 0 < 5192 ^ 25)
    calc
      _ ≤ (1398102 ^ 13 * 10000 ^ 25) * 5 ^ 13 * (branch N 5).card ^ 25 := ht
      _ ≤ (2 ^ 320 * 5192 ^ 25) * (Five.clockBand N).card ^ 25 :=
        Nat.mul_le_mul (by decide +kernel)
          (Nat.pow_le_pow_left (card_le_card (branch_subset N 5)) 25)
      _ = _ := by rw [mul_right_comm]
  have hp := (branch_pos (N := N) fast_one (by decide) (by simpa using h)).trans_le
    (card_le_card (branch_subset N 1))
  exact (Nat.pow_le_pow_left (by omega : N ≤ 2560) 13).trans
    ((by decide +kernel : 2560 ^ 13 ≤ 2 ^ 320).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hp 25)))

end SproutPrice

/-- The branch at five and the exact landing cutoff cost at most 320 bits. -/
theorem sprout_power_tight (N : ℕ) (h : 2 ^ 12 ≤ N) :
    N ^ 13 ≤ 2 ^ 320 * (Five.clockBand N).card ^ 25 :=
  SproutPrice.start N (by omega)

set_option exponentiation.threshold 500 in
/-- A uniform 13/25 lower bound for the original accelerated and ordinary clocks. -/
theorem sprout_power (N : ℕ) (h : 2 ^ 12 ≤ N) :
    N ^ 13 ≤ 2 ^ 400 * (Five.clockBand N).card ^ 25 :=
  (sprout_power_tight N h).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by decide : 320 ≤ 400)))

/-- Linear density up to a prescribed binary endpoint. -/
theorem sprout_interpolate {N M P : ℕ} (h : 2 ^ 9 ≤ N) (hn : N ≤ 2 ^ M)
    (hb : 12 * M + 320 ≤ 25 * P) : N ≤ 2 ^ P * (Five.clockBand N).card := by
  apply (Nat.pow_le_pow_iff_left (by decide : (25 : ℕ) ≠ 0)).mp
  calc
    N ^ 25 = N ^ 12 * N ^ 13 := pow_add N 12 13
    _ ≤ (2 ^ M) ^ 12 * (2 ^ 320 * (Five.clockBand N).card ^ 25) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hn 12) (SproutPrice.start N h)
    _ = 2 ^ (12 * M + 320) * (Five.clockBand N).card ^ 25 := by
      rw [← pow_mul, Nat.mul_comm M 12, pow_add, mul_assoc]
    _ ≤ 2 ^ (25 * P) * (Five.clockBand N).card ^ 25 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)
    _ = _ := by rw [Nat.mul_comm 25 P, pow_mul, mul_pow]

end CollatzLocal.Narrow
end
