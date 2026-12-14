module

public import Level.Count.Forecast.CrateDefs
public import Level.Count.Power.PowerGuardFace
import Mathlib.Data.Nat.Log

/-!
# Depth exclusion on the sparse unmarked grid

The cutoff first uses the dyadic angle and the alternative lower bounds
on the numerator. For each remaining depth the congruence fixes a single
arithmetic progression. Its first member above the lower endpoint, or
the next member if the first is a multiple of three, is no greater than
any admissible numerator.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Crate
open CollatzPosDens PowerGuard

variable {u i l h b k s n m z lo : ℕ} {a : ℤ} {B : ℝ}

private theorem ceil_le (hm : 0 < m) : ceilDiv n m ≤ k ↔ n ≤ k * m :=
  (Nat.le_mul_iff_le_left hm).symm

theorem candidate_le (hm : 0 < m) (hl : lo ≤ n) (hc : m ∣ n + z) (hn : ¬ 3 ∣ n) :
    candidate lo z m ≤ n := by
  obtain ⟨q, hq⟩ := hc
  rw [mul_comm m q] at hq
  let p := ceilDiv (lo + z) m
  have hp : p ≤ q := (ceil_le hm).mpr ((Nat.add_le_add_right hl z).trans_eq hq)
  change (if (p * m - z) % 3 = 0 then p * m - z + m else p * m - z) ≤ n
  split
  next ht =>
    have hpq : p < q := by
      apply lt_of_le_of_ne hp
      intro he
      rw [he, ← hq, Nat.add_sub_cancel] at ht
      exact hn (Nat.dvd_of_mod_eq_zero ht)
    have hstep := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hpq)
    rw [Nat.succ_mul] at hstep
    have hstart : lo + z ≤ p * m := (ceil_le hm).mp le_rfl
    omega
  have hstep := Nat.mul_le_mul_right m hp
  omega

private theorem power_cut {v : ℕ} (h : (2 : ℕ) ^ v ≤ 3 ^ s) : 200 * v ≤ 317 * s := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ((2 : ℕ) ^ v) ^ 200 := by rw [Nat.mul_comm 200 v, pow_mul]
    _ ≤ (3 ^ s) ^ 200 := Nat.pow_le_pow_left h 200
    _ = ((3 : ℕ) ^ 200) ^ s := by rw [← pow_mul, ← pow_mul, Nat.mul_comm s 200]
    _ ≤ ((2 : ℕ) ^ 317) ^ s :=
      Nat.pow_le_pow_left (by decide +kernel : (3 : ℕ) ^ 200 < 2 ^ 317).le s
    _ = _ := by rw [pow_mul]

private theorem bit_bound (hcenter : 2 ^ (u + 1) * n ≤ 3 ^ s)
    (hu : n * 2 ^ (u + l) ≤ (i + 1) * 3 ^ s) :
    n * 2 ^ (u + bits i l) ≤ 3 ^ s := by
  rw [bits]
  split
  next hi => simpa only [hi, zero_add, one_mul] using hu
  let p := Nat.log2 i + 1
  change n * 2 ^ (u + (l - p)) ≤ 3 ^ s
  rcases le_total p l with hp | hp
  · have hi : i + 1 ≤ 2 ^ p := by
      rw [show p = Nat.log 2 i + 1 by unfold p; rw [Nat.log2_eq_log_two]]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) i
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ) ^ p)
    rw [mul_assoc, ← pow_add, Nat.add_assoc u, Nat.sub_add_cancel hp, mul_comm (3 ^ s)]
    exact hu.trans (Nat.mul_le_mul_right _ hi)
  rw [Nat.sub_eq_zero_of_le hp, Nat.add_zero, mul_comm]
  exact (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) (Nat.le_succ u))).trans hcenter

theorem first_le (hlow : 22 ≤ s) (hcenter : 2 ^ (u + 1) * n ≤ 3 ^ s)
    (hq : 128 ≤ n ∨ 4 * (270 + u) < 9 * (s + 46))
    (hu : n * 2 ^ (u + l) ≤ (i + 1) * 3 ^ s) : first u i l ≤ s := by
  refine max_le hlow ?_
  rcases hq with hq | hq
  · refine min_le_of_right_le ?_
    have h : (2 : ℕ) ^ (u + bits i l + 7) ≤ 3 ^ s := by
      rw [pow_add, mul_comm]
      exact (Nat.mul_le_mul_right _ hq).trans (bit_bound hcenter hu)
    have := power_cut h
    omega
  exact min_le_of_left_le (by omega)

private theorem occupied (hp : 0 < n) (hn : ¬ 3 ∣ n)
    (hq : 128 ≤ n ∨ 4 * (270 + u) < 9 * (s + 46))
    (hc : 2 ^ h ∣ n + b * 3 ^ s)
    (hl : i * 3 ^ s ≤ n * 2 ^ (u + l)) (hu : n * 2 ^ (u + l) ≤ (i + 1) * 3 ^ s) :
    clear u i l h b s ≠ true := by
  let lo := max (if 4 * (270 + u) < 9 * (s + 46) then 1 else 128)
    (ceilDiv (i * 3 ^ s) (2 ^ (u + l)))
  have hD : 0 < (2 : ℕ) ^ (u + l) := by positivity
  have hlow : lo ≤ n := by
    refine max_le ?_ ((ceil_le hD).mpr hl)
    split <;> omega
  have hhigh := (Nat.le_div_iff_mul_le hD).mpr hu
  intro bad
  simp only [clear, decide_eq_true_eq] at bad
  exact bad.elim (hlow.trans hhigh).not_gt
    ((candidate_le (by positivity) hlow hc hn).trans hhigh).not_gt

private theorem indivisible (e : Trial s u (n : ℤ) B) : ¬ 3 ∣ n := by
  have hs := e.low
  have hr := e.unit.map (residueReduction (by omega : 1 ≤ s))
  rw [map_intCast, Int.cast_natCast] at hr
  have hv : IsUnit (n : ZMod 3) := hr
  exact fun h => hv.ne_zero ((ZMod.natCast_eq_zero_iff n 3).mpr h)

/-- A certified cell contains no admissible conductor below k. In particular,
a bound of 146 excludes every trial in the stated range. -/
theorem sound (c : Check u i l h b k) (e : Trial s u a B) (hs : s ≤ 145)
    (hq : 128 ≤ a ∨ 4 * (270 + u) < 9 * (s + 46))
    (hc : (2 : ℤ) ^ h ∣ a + b * 3 ^ s)
    (hl : (i : ℝ) / 2 ^ l ≤ (2 : ℝ) ^ u * a / 3 ^ s)
    (hu : (2 : ℝ) ^ u * a / 3 ^ s ≤ ((i : ℝ) + 1) / 2 ^ l) : k ≤ s := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, a = (n : ℤ) := ⟨a.toNat, (Int.toNat_of_nonneg e.pos.le).symm⟩
  subst a
  have hp : 0 < n := by exact_mod_cast e.pos
  have hq' : 128 ≤ n ∨ 4 * (270 + u) < 9 * (s + 46) := by omega
  have hc' : 2 ^ h ∣ n + b * 3 ^ s := by exact_mod_cast hc
  have he : 2 ^ (u + 1) * n ≤ 3 ^ s := by exact_mod_cast e.center
  rw [Int.cast_natCast, div_le_div_iff₀ (by positivity) (by positivity)] at hl
  rw [Int.cast_natCast, div_le_div_iff₀ (by positivity) (by positivity)] at hu
  have hl' : i * 3 ^ s ≤ n * 2 ^ (u + l) := by
    rw [pow_add, mul_comm n, mul_right_comm _ (2 ^ l) n]
    exact_mod_cast hl
  have hu' : n * 2 ^ (u + l) ≤ (i + 1) * 3 ^ s := by
    rw [pow_add, mul_comm n, mul_right_comm _ (2 ^ l) n]
    exact_mod_cast hu
  have hfirst := first_le e.low he hq' hu'
  change Five.Swap.checkRange (clear u i l h b) (first u i l)
    (min k 146 - first u i l) = true at c
  by_contra! hlt
  exact occupied hp (indivisible e) hq' hc' hl' hu'
    (Five.Swap.checkRange_sound c hfirst (by omega))

-- The first residue at depth 52 is 231 in [128,342]. It must be skipped,
-- and the next member is 359. A valid residue occurs at depth 53.
example : Check 61 0 13 7 9 53 ∧ ¬ Check 61 0 13 7 9 54 := by decide +kernel
example : Check 204 10 12 17 117 146 := by decide +kernel

end CollatzLocal.Narrow.Crate
end
