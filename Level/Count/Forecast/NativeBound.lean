module

public import Level.Count.Forecast.NativeClockDefs
public import Level.Count.Forecast.NativeTransfer
public import Mathlib.Data.Nat.Log

/-!
# A finite stopping inequality

At the first time the transformed strip has width at least 2²⁰, its
central 126/128 can meet the support of the profile only when the original
strip contains the full range [0,8192]. A charge at count 400 is zero.
-/

@[expose] public section
namespace CollatzLocal.Narrow

noncomputable def nativeWidth (j t : ℕ) : ℝ := 2 ^ t / (2 ^ 67 * 3 ^ j)

theorem nativeWidth_pos (j t : ℕ) : 0 < nativeWidth j t := by
  unfold nativeWidth
  positivity

theorem nativeWidth_cut (j : ℕ) : 8192 ≤ nativeWidth j (nativeCut j) / 128 := by
  have hl : (3 : ℝ) ^ j ≤ 2 ^ (Nat.log 2 (3 ^ j) + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 ^ j)).le
  rw [nativeWidth, nativeCut, pow_add, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  rw [pow_succ] at hl
  linarith only [hl]

theorem nativeCut_step (j : ℕ) : nativeCut j ≤ nativeCut (j+1) := by
  exact Nat.add_le_add_left
    (Nat.log_mono_right (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))) _

set_option exponentiation.threshold 1028 in
theorem nativeCut_le {j : ℕ} (h : j ≤ 400) : nativeCut j < 1028 := by
  have hu : (3 : ℕ)^j < 2^900 :=
    (Nat.pow_le_pow_right (by decide) h).trans_lt (by decide +kernel)
  have hh := Nat.log_lt_of_lt_pow (by positivity) hu
  unfold nativeCut
  omega

structure NativeReady (T : NativeTables) : Prop where
  cap : ∀ j, 41 ≤ j → j ≤ 400 → T.charge j (nativeCut j) 0 8192 ≤
    max 0 ((nativeFloor j : ℝ) / 100000 - 1/2000)
  last : ∀ t ≤ nativeCut 400, ∀ x, T.density 400 t x = 0

/-- Clocked probabilities on the unchanged suffix. -/
structure NativeLaw (P : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ j t a b, 0 ≤ P j t a b
  step : ∀ j t a b, t < 1028 → P j t a b =
    (P j (t+1) (2*a) (2*b) + P (j+1) (t+1) ((2*a-1)/3) ((2*b-1)/3)) / 2
  term : ∀ j a b, 41 ≤ j → j ≤ 400 → a < 0 → 8192 ≤ b →
    (nativeFloor j : ℝ) / 100000 - 1/2000 ≤ P j (nativeCut j) a b

namespace NativeReady

variable {T : NativeTables} {P : ℕ → ℕ → ℝ → ℝ → ℝ}

noncomputable def credit (T : NativeTables) (j t : ℕ) (a b : ℝ) :=
  T.charge j t (a + (b-a)/128) (b - (b-a)/128)

private theorem at_cut (h : NativeReady T) (hp : NativeLaw P)
    {j : ℕ} {a b : ℝ} (hj : 41 ≤ j) (hk : j ≤ 400)
    (hw : b - a = nativeWidth j (nativeCut j)) :
    credit T j (nativeCut j) a b ≤ P j (nativeCut j) a b := by
  have hw' := nativeWidth_cut j
  rw [← hw] at hw'
  have ha : a + (b-a)/128 ≤ b - (b-a)/128 := by linarith
  unfold credit
  by_cases hc : a < 0 ∧ 8192 ≤ b
  · exact (T.charge_cap _ _ ha).trans ((h.cap j hj hk).trans
      (max_le (hp.nonneg _ _ _ _) (hp.term j a b hj hk hc.1 hc.2)))
  have hout : b - (b-a)/128 ≤ 0 ∨ 8192 ≤ a + (b-a)/128 := by
    by_cases hu : a < 0
    · left
      have : b < 8192 := lt_of_not_ge fun hn => hc ⟨hu, hn⟩
      linarith
    · right; linarith
  rw [T.charge_vanish _ _ ha hout]
  exact hp.nonneg _ _ _ _

private theorem credit_step (T : NativeTables) (j t : ℕ) {a b : ℝ} (hab : a ≤ b) :
    credit T j t a b ≤ (credit T j (t+1) (2*a) (2*b) +
      credit T (j+1) (t+1) ((2*a-1)/3) ((2*b-1)/3)) / 2 := by
  have ha : a + (b-a)/128 ≤ b - (b-a)/128 := by linarith
  refine (T.charge_step j t ha).trans_eq ?_
  unfold credit
  congr 3 <;> ring

theorem lower (h : NativeReady T) (hp : NativeLaw P) {j t : ℕ} {a b : ℝ}
    (hj : 41 ≤ j) (hk : j ≤ 400) (ht : t ≤ nativeCut j)
    (hw : b - a = nativeWidth j t) : credit T j t a b ≤ P j t a b := by
  suffices ∀ n j t, t+n = 1028 → 41 ≤ j → j ≤ 400 → t ≤ nativeCut j →
      ∀ a b, b - a = nativeWidth j t → credit T j t a b ≤ P j t a b from
    this (1028-t) j t (Nat.add_sub_of_le (ht.trans (nativeCut_le hk).le)) hj hk ht a b hw
  intro n
  induction n with
  | zero =>
    intro i u hu _ hi ht
    have := ht.trans_lt (nativeCut_le hi)
    omega
  | succ n ih =>
    intro i u hu hi hj ht l r hw
    by_cases he : i = 400
    · subst i
      have hh : T.density 400 u = fun _ => 0 := funext (h.last u ht)
      rw [credit, NativeTables.charge, hh]
      simpa using hp.nonneg 400 u l r
    rcases ht.eq_or_lt with hcut | hcut
    · subst u; exact at_cut h hp hi hj hw
    have hl : l ≤ r := sub_nonneg.mp ((nativeWidth_pos i u).le.trans_eq hw.symm)
    refine (credit_step T i u hl).trans ?_
    rw [hp.step i u l r (by omega)]
    refine div_le_div_of_nonneg_right (add_le_add
      (ih i (u+1) (by omega) hi hj hcut _ _ ?_)
      (ih (i+1) (u+1) (by omega) (by omega) (by omega)
        (Nat.le_trans hcut (nativeCut_step i)) _ _ ?_)) (by norm_num)
    · rw [show 2*r - 2*l = 2*(r-l) by ring, hw, nativeWidth, nativeWidth, pow_succ]
      ring
    · rw [show (2*r-1)/3 - (2*l-1)/3 = 2/3*(r-l) by ring, hw,
        nativeWidth, nativeWidth, pow_succ, pow_succ]
      ring

end NativeReady

end CollatzLocal.Narrow
end
