module
public import FanMaskData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exact reverse kernel for the stationary mask. The forward probability
is always evaluated at the successor of the reverse step. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan

set_option maxHeartbeats 1200000

def maskW (x : ℕ) : ℝ := maskWN x
def maskH (x : ℕ) : ℝ := maskHN x

def maskLaw : Kernel := fun x e =>
  if x%3 = 0 then (if e then 0 else 1) else (maskWeight x e : ℝ) / maskW x

def maskP : Kernel := fun x e =>
  let y := move x e
  (if e then maskH y else maskW y - maskH y) / maskW y

theorem maskW_mod (x : ℕ) : maskW (x%243) = maskW x := by
  rw [maskW, maskW, maskWN_mod]

theorem maskH_mod (x : ℕ) : maskH (x%81) = maskH x := by
  rw [maskH, maskH, maskHN_mod]

theorem maskH_mod243 (x : ℕ) : maskH (x%243) = maskH x := by
  rw [maskH, maskH, maskHN_mod243]

theorem maskW_lower (x : ℕ) (hx : x%3 ≠ 0) : 72627401 ≤ maskW x := by
  unfold maskW
  exact_mod_cast maskWN_lower x hx

theorem maskW_upper (x : ℕ) : maskW x ≤ 126301055 := by
  unfold maskW
  exact_mod_cast maskWN_upper x

theorem maskW_pos (x : ℕ) (hx : x%3 ≠ 0) : 0 < maskW x :=
  lt_of_lt_of_le (by norm_num) (maskW_lower x hx)

theorem maskW_ratio (x y : ℕ) (hx : x%3 ≠ 0) : maskW y ≤ 174/100 * maskW x := by
  linarith only [maskW_lower x hx, maskW_upper y]

theorem maskW_twice (x y : ℕ) (hx : x%3 ≠ 0) : maskW y ≤ 2 * maskW x := by
  linarith only [maskW_lower x hx, maskW_upper y]

theorem maskW_div (x y : ℕ) (hx : x%3 ≠ 0) : maskW y / maskW x ≤ 174/100 :=
  (div_le_iff₀ (maskW_pos x hx)).mpr (maskW_ratio x y hx)

theorem maskH_lower (x : ℕ) : 15036 * maskW x ≤ 100000 * maskH x := by
  unfold maskW maskH
  exact_mod_cast maskHN_lower x

theorem maskH_upper (x : ℕ) : 100000 * maskH x ≤ 15399 * maskW x := by
  unfold maskW maskH
  exact_mod_cast maskHN_upper x

theorem maskH_bounds (x : ℕ) (hx : x%3 ≠ 0) :
    15036/100000 ≤ maskH x / maskW x ∧ maskH x / maskW x ≤ 15399/100000 := by
  rw [le_div_iff₀ (maskW_pos x hx), div_le_iff₀ (maskW_pos x hx)]
  constructor <;> linarith only [maskH_lower x, maskH_upper x]

theorem maskLaw_mod (x : ℕ) (e : Bool) : maskLaw (x%243) e = maskLaw x e := by
  rw [maskLaw, maskLaw, Nat.mod_mod_of_dvd x (by decide : 3 ∣ 243),
    maskWeight_mod, maskW_mod]

theorem maskLaw_mod_of_dvd {d : ℕ} (hd : 243 ∣ d) (x : ℕ) (e : Bool) :
    maskLaw (x%d) e = maskLaw x e := by
  rw [← maskLaw_mod (x%d), Nat.mod_mod_of_dvd x hd, maskLaw_mod]

/-- Forget the highest input trit when reading a marked successor. -/
theorem mask_move_mod (x : ℕ) (e : Bool) (hx : x%3 ≠ 0) :
    move (x%243) e % 81 = move x e % 81 := by
  cases e with
  | false => simp only [move, Bool.false_eq_true, ↓reduceIte]; omega
  | true =>
    simp only [move, ↓reduceIte]
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (2*x-1)]
    have h : (2*(x%243)-1)%243 = (2*x-1)%243 := by omega
    exact congrArg (· / 3) h

theorem mask_move_mod729 (x : ℕ) (e : Bool) (hx : x%3 ≠ 0) :
    move (x%729) e % 243 = move x e % 243 := by
  cases e with
  | false => simp only [move, Bool.false_eq_true, ↓reduceIte]; omega
  | true =>
    simp only [move, ↓reduceIte]
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (2*x-1)]
    have h : (2*(x%729)-1)%729 = (2*x-1)%729 := by omega
    exact congrArg (· / 3) h

theorem maskP_mod729 (x : ℕ) (e : Bool) (hx : x%3 ≠ 0) :
    maskP (x%729) e = maskP x e := by
  have h := mask_move_mod729 x e hx
  have hw : maskW (move (x%729) e) = maskW (move x e) := by
    rw [← maskW_mod (move (x%729) e), h, maskW_mod]
  have hh : maskH (move (x%729) e) = maskH (move x e) := by
    rw [← maskH_mod243 (move (x%729) e), h, maskH_mod243]
  simp only [maskP, hw, hh]

theorem maskLaw_nonunit (x : ℕ) (hx : x%3 = 0) :
    maskLaw x false = 1 ∧ maskLaw x true = 0 := by simp [maskLaw,hx]

theorem maskLaw_eq (x : ℕ) (e : Bool) (hx : x%3 ≠ 0) :
    maskLaw x e = (maskWeight x e : ℝ) / maskW x := by
  simp only [maskLaw, hx, ↓reduceIte]

theorem maskLaw_false (x : ℕ) (hx : x%3 ≠ 0) :
    maskLaw x false = (maskA x : ℝ) / maskW x := maskLaw_eq x false hx

theorem maskLaw_true (x : ℕ) (hx : x%3 ≠ 0) :
    maskLaw x true = (maskB x : ℝ) / maskW x := maskLaw_eq x true hx

theorem maskLaw_mul (x : ℕ) (e : Bool) (hx : x%3 ≠ 0) :
    maskLaw x e * maskW x = (maskWeight x e : ℝ) := by
  rw [maskLaw_eq x e hx, div_mul_cancel₀ _ (maskW_pos x hx).ne']

/-- Clear the transition denominator. Both coefficients are read at five
trits, independently of the values substituted for the future costs. -/
theorem maskLaw_expect (x : ℕ) (hx : x%3 ≠ 0) (a b : ℝ) :
    (maskLaw x false * a + maskLaw x true * b) * maskW x =
      (maskA (x%243) : ℝ) * a + (maskB (x%243) : ℝ) * b := by
  rw [add_mul, mul_right_comm, mul_right_comm (maskLaw x true), maskLaw_mul x false hx,
    maskLaw_mul x true hx, maskA_mod, maskB_mod]
  rfl

theorem maskLaw_expect_le (x : ℕ) (hx : x%3 ≠ 0) (a b c : ℝ) :
    maskLaw x false * a + maskLaw x true * b ≤ c ↔
      (maskA (x%243) : ℝ) * a + (maskB (x%243) : ℝ) * b ≤ c * maskW x := by
  rw [← maskLaw_expect x hx, mul_le_mul_iff_left₀ (maskW_pos x hx)]

theorem maskFair : Fair maskLaw where
  nn x e := by
    by_cases hx : x%3 = 0
    · cases e <;> simp [maskLaw,hx]
    · rw [maskLaw_eq x e hx]
      exact div_nonneg (Nat.cast_nonneg _) (maskW_pos x hx).le
  total x := by
    by_cases hx : x%3 = 0
    · simp [maskLaw,hx]
    · rw [maskLaw_false x hx, maskLaw_true x hx, ← add_div, ← Nat.cast_add, mask_sum]
      exact div_self (maskW_pos x hx).ne'
  action x e h := by
    cases e with
    | false => exact Or.inl rfl
    | true =>
      by_cases hx : x%3 = 0
      · rw [(maskLaw_nonunit x hx).2] at h
        exact False.elim ((lt_irrefl _) h)
      · by_cases h9 : x%9 = 2 ∨ x%9 = 8
        · exact Or.inr h9
        · rw [maskLaw_true x hx, maskB, ite_eq_right h9, Nat.cast_zero, zero_div] at h
          exact False.elim ((lt_irrefl _) h)

theorem maskP_pos (x : ℕ) (e : Bool) (hx : x%3 ≠ 0) (he : legal x e) :
    0 < maskP x e := by
  have hw := maskW_pos _ (next_unit hx he)
  apply div_pos _ hw
  split
  · linarith only [hw, maskH_lower (move x e)]
  · linarith only [hw, maskH_upper (move x e)]

theorem maskWeight_forward (x : ℕ) (e : Bool) (he : legal x e) :
    (maskWeight x e : ℝ) = 3^(bit e) *
      (if e then maskH (move x e) else maskW (move x e) - maskH (move x e)) := by
  cases e with
  | false =>
    simp only [maskWeight, maskA, bit, move, Bool.false_eq_true, ↓reduceIte, pow_zero,
      one_mul, maskW, maskH, Nat.cast_sub (maskHN_le (2*x))]
  | true =>
    have h9 : x%9 = 2 ∨ x%9 = 8 := he.resolve_left (by decide)
    simp only [maskWeight, maskB, ite_eq_left h9, bit, move, ↓reduceIte, pow_one, maskH,
      Nat.cast_mul, Nat.cast_ofNat]

theorem maskFlow : Flow maskLaw maskW maskP where
  toFair := maskFair
  pos := maskW_pos
  probPos := maskP_pos
  balance x e hx he := by
    have hw := maskW_pos _ (next_unit hx he)
    rw [maskLaw_mul x e hx, maskWeight_forward x e he, maskP]
    rw [mul_assoc, mul_div_cancel₀ _ hw.ne']

#print axioms maskFlow
#print axioms maskW_ratio
#print axioms maskH_bounds
#print axioms maskLaw_expect_le

end CollatzLocal.TritCube.Path.Fan
end
end
