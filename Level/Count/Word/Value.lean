module

public import Level.FixedTime.Word

/-! Mask values and positive inverse paths with a fixed number of ordinary steps. -/

@[expose] public section
namespace CollatzLocal.Fold
open Finset CollatzPosDens.Level.FixedTime

def numerator : BWord → ℕ
  | [] => 0
  | false :: v => numerator v
  | true :: v => 2 ^ v.length + 3 * numerator v

theorem numerator_id (w : BWord) :
    (numerator w : ℚ) = 2 ^ w.length * boff w := by
  induction w with
  | nil => simp [numerator,boff]
  | cons b v ih =>
    cases b <;> simp [numerator,boff,ih,pow_succ] <;> ring

theorem numerator_bound (w : BWord) :
    2 ^ ones w * (numerator w + 2 ^ w.length) ≤ 3 ^ ones w * 2 ^ w.length := by
  induction w with
  | nil => simp [numerator]
  | cons b v ih =>
    cases b
    · simp [numerator, ones, pow_succ] at *
      nlinarith [Nat.zero_le (2 ^ v.count true * numerator v)]
    · simp [ones, numerator, pow_succ] at *
      nlinarith

noncomputable def cell (r q D x y : ℕ) : ℕ :=
  (2 ^ D * x + 3 ^ r * (3 ^ q - y)) % 3 ^ (r + q)

theorem cell_eq {r q D x y : ℕ} (hy : y < 3 ^ q) :
    cell r q D x y + 3 ^ r * y ≡ 2 ^ D * x [MOD 3 ^ (r + q)] := by
  refine ((Nat.mod_modEq _ _).add_right _).trans ?_
  rw [add_assoc, ← mul_add, Nat.sub_add_cancel hy.le, ← pow_add, add_comm]
  simp [Nat.ModEq]

def reaches (r q D y x z : ℕ) : Prop :=
  Odd z ∧ z % 3 ^ q = y ∧ tmap^[D] z = x ∧ collatz^[D + r] z = x ∧
  collatzAccel^[r] z = oddPart x ∧ 2 ^ D * x ≤ 2 * (3 ^ r * z) ∧
  3 ^ r * z ≤ 2 ^ D * x

theorem from_cell {r q D x y : ℕ} (hy : y < 3 ^ q) (hx : 2 * 3 ^ r ≤ 2 ^ r * x)
    {w : BWord} (hw : w.length = D) (hr : ones w = r) (hl : w.getLast? = some true)
    (hc : numerator w % 3 ^ (r + q) = cell r q D x y) :
    ∃ z, reaches r q D y x z := by
  have h1 : numerator w + 3 ^ r * y ≡ 2 ^ D * x [MOD 3 ^ (r + q)] := by
    refine (Nat.ModEq.add_right _
      (show numerator w ≡ cell r q D x y [MOD 3 ^ (r + q)] from ?_)).trans (cell_eq hy)
    rw [← hc]
    exact (Nat.mod_modEq _ _).symm
  have h2 : numerator w ≡ 2 ^ D * x [MOD 3 ^ r] := by
    refine Nat.ModEq.trans ?_ (Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) h1)
    rw [add_comm]
    exact Nat.ModEq.modulus_mul_add.symm
  have small : 2 * numerator w ≤ 2 ^ D * x := by
    have h := numerator_bound w
    rw [hw,hr] at h
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ r)
    nlinarith [Nat.mul_le_mul_right (2 ^ D) hx, Nat.zero_le (2 ^ r * 2 ^ D)]
  obtain ⟨z,hz⟩ := h2.dvd'
  have h3 : numerator w + 3 ^ r * z = 2 ^ D * x := by omega
  have hm : y ≡ z [MOD 3 ^ q] := by
    rw [← h3, pow_add] at h1
    exact Nat.ModEq.mul_left_cancel' (by positivity : 3 ^ r ≠ 0)
      (Nat.ModEq.add_left_cancel' _ h1)
  have hn : 1 ≤ x := Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at hx
    exact (by positivity : 0 < 2 * 3 ^ r).not_ge hx)
  have he : bsrc w (x : ℚ) = z := by
    have hp := congrArg (fun a : ℕ => (a : ℚ)) h3
    push_cast at hp
    have h := congrArg (fun a : ℚ => 2 ^ w.length * a) (affine_identity w x)
    rw [numerator_id, hw] at hp
    rw [bwt,hr,hw, mul_add, ← mul_assoc, mul_div_cancel₀ _ (by positivity)] at h
    exact mul_left_cancel₀ (by positivity : (3:ℚ) ^ r ≠ 0) (by linarith)
  refine ⟨z,odd_of_bsrc hn hl he, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · exact (show z % 3 ^ q = y % 3 ^ q from hm.symm).trans (Nat.mod_eq_of_lt hy)
  · rw [← hw]; exact tmap_iterate_of_bsrc hn he
  · rw [← hw,← hr]; exact collatz_iterate_of_bsrc hn he
  · rw [← hr]; exact collatzAccel_iterate_aux w hn hl he

end CollatzLocal.Fold
end
