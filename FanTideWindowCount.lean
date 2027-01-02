module
public import FanTideWindowDefs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A low binary prefix and an observed trit address specify a residue
modulo the product. Only the quotient remains free. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Finset Predict Forecast
set_option maxHeartbeats 1400000

variable {A : Finset ℕ} {r : ℕ → ℕ} {a b R i p l t : ℕ}

theorem window_count (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y)
    (ht : 3^l ≤ 2^t) (hR : R ≤ l) (hbt : b ≤ t) (j p : ℕ) :
    Forecast.weight (tritClass A R j) (code l t) b p ≤ 1 + (2:ℝ)^(t-b)/3^R := by
  let n := 2^b * 3^R
  let S := cohort (tritClass A R j) (code l t) b p
  have hq : S.card ≤ 2^(t-b)/3^R + 1 := by
    rw [← card_range (2^(t-b)/3^R + 1)]
    apply card_le_card_of_injOn (fun x => code l t x / n)
    · intro x _
      have hsmall : code l t x < 2^t := (Nat.mod_lt _ (Nat.pow_pos (by decide : 0<3))).trans_le ht
      have hu : code l t x/n ≤ 2^t/n := Nat.div_le_div_right hsmall.le
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      have hpow : 2^t/n = 2^(t-b)/3^R := by
        rw [show n = 2^b*3^R from rfl,← Nat.div_div_eq_div_mul,
          show 2^t = 2^b * 2^(t-b) by rw [← pow_add,Nat.add_sub_of_le hbt],
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos b)]
      exact hu.trans_eq hpow
    intro x hx y hy he
    obtain ⟨hxt,hp⟩ := mem_filter.mp hx
    obtain ⟨hyt,hp'⟩ := mem_filter.mp hy
    obtain ⟨hxa,hxj⟩ := mem_filter.mp hxt
    obtain ⟨hya,hyj⟩ := mem_filter.mp hyt
    have hm : code l t x % 3^R = code l t y % 3^R := by
      simp only [code,Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hR)]
      exact Nat.ModEq.mul_left (2^t) (show x ≡ y [MOD 3^R] from hxj.trans hyj.symm)
    have hw : code l t x % n = code l t y % n :=
      (Nat.modEq_and_modEq_iff_modEq_mul
        (Nat.Coprime.pow b R (by decide : Nat.Coprime 2 3))).mp ⟨hp.trans hp'.symm,hm⟩
    change code l t x / n = code l t y / n at he
    apply inj x hxa y hya
    calc
      _ = _ := (Nat.mod_add_div (code l t x) n).symm
      _ = _ := by rw [hw,he,Nat.mod_add_div]
  have hnat : (2^(t-b)/3^R : ℕ)*3^R ≤ 2^(t-b) := Nat.div_mul_le_self _ _
  have hreal : ((2^(t-b)/3^R : ℕ):ℝ) ≤ (2:ℝ)^(t-b)/3^R := by
    rw [le_div_iff₀ (by positivity : 0 < (3:ℝ)^R)]
    exact_mod_cast hnat
  change (S.card : ℝ) ≤ _
  have hq' := Nat.cast_le (α:=ℝ) |>.mpr hq
  rw [Nat.cast_add,Nat.cast_one] at hq'
  linarith only [hq',hreal]

#print axioms window_count
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
