module
public import FanInitialData

/-! The upper envelope for a marginal of either letter. The first forty
dates retain the six-trit dependence. From date forty onward one constant
envelope per letter suffices, since the two weights add to the denominator. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Initial

set_option maxHeartbeats 2000000

theorem column_mod (x : ℕ) : column (x%729) = column x := by
  simp only [column,Nat.mod_mod]

theorem step_lift (x : ℕ) (hx : x%3 ≠ 0) : stepTest x := by
  have h := finite_step (x%2187) (Nat.mod_lt _ (by decide))
  have h3 : x%2187%243 = x%243 := Nat.mod_mod_of_dvd x (by decide)
  have h6 : x%2187%729 = x%729 := Nat.mod_mod_of_dvd x (by decide)
  have hA : maskA (x%2187) = maskA x := by
    rw [← maskA_mod (x%2187),h3,maskA_mod]
  have hB : maskB (x%2187) = maskB x := by
    rw [← maskB_mod (x%2187),h3,maskB_mod]
  have hW : maskWN (x%2187) = maskWN x := by
    rw [← maskWN_mod (x%2187),h3,maskWN_mod]
  have hc : column (x%2187) = column x := by
    rw [← column_mod (x%2187),h6,column_mod]
  have hm (e : Bool) : column (move (x%2187) e) = column (move x e) := by
    have hh : move (x%2187) e %729 = move x e %729 := by
      cases e with
      | false => simp only [move,Bool.false_eq_true,↓reduceIte]; omega
      | true =>
        simp only [move,↓reduceIte]
        rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (2*x-1)]
        have a : (2*(x%2187)-1)%2187 = (2*x-1)%2187 := by omega
        exact congrArg (· / 3) a
    rw [← column_mod (move (x%2187) e),hh,column_mod]
  unfold stepTest at h
  rw [hW,hA,hB,hc,hm,hm] at h
  exact h

private theorem crop {i n : ℕ} (x : ℕ) (hi : i<n) :
    lane (x%radix^n) i = lane x i := by
  rw [lane,lane,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self x,
    ← pow_succ, Nat.mod_mod_of_dvd _ (pow_dvd_pow radix hi)]

private theorem seed (p : ℕ) (b e : Bool) :
    lane (prevCol p b) (bit e) = if b=e then 1000000 else 0 := by
  have hb : bit e < 2 := by cases e <;> decide
  rw [prevCol, crop _ (show bit e < 82 by omega), ← crop _ hb,
    Nat.add_mul_mod_self_left, crop _ hb]
  cases b <;> cases e <;> decide

private theorem advance (p : ℕ) (b e : Bool) (i : ℕ) (hi : i<40) :
    lane (prevCol p b) (2*(i+1)+bit e) = lane p (2*i+bit e) := by
  have hb : bit e < 2 := by cases e <;> decide
  have hm : initial b < radix^2 := by cases b <;> decide
  rw [prevCol,crop _ (show 2*(i+1)+bit e < 82 by omega),
    show 2*(i+1)+bit e = 2+(2*i+bit e) by omega, lane, pow_add,
    ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < radix^2),
    Nat.div_eq_of_lt hm,zero_add]
  rfl

def entry (x i : ℕ) (e : Bool) := lane (column x) (2*i+bit e)

theorem entry_le (x i : ℕ) (e : Bool) (hi : i<41) :
    entry x i e ≤ nominal e + priceN i := by
  have hb : bit e < 2 := by cases e <;> decide
  have h := comparison (envelopes ⟨x%729,Nat.mod_lt _ (by decide)⟩)
    (i:=2*i+bit e) (by omega)
  have hcap : lane ceilingWord (2*i+bit e) = nominal e + priceN i :=
    prices ⟨i,hi⟩ e
  simpa only [column_mod,one_mul,zero_mul,add_zero,hcap,entry] using h

theorem entry_zero (x : ℕ) (e : Bool) (hx : x%3 ≠ 0) :
    1000000 * maskWeight x e ≤ maskWN x * entry x 0 e := by
  have hb : bit e < 2 := by cases e <;> decide
  have h := comparison (step_lift x hx) (i:=bit e) (by omega)
  rw [seed,seed] at h
  cases e <;> simpa [entry,maskWeight,Nat.mul_comm] using h

theorem entry_step (x i : ℕ) (e : Bool) (hx : x%3 ≠ 0) (hi : i<40) :
    maskA x * entry (move x false) i e + maskB x * entry (move x true) i e ≤
      maskWN x * entry x (i+1) e := by
  have hb : bit e < 2 := by cases e <;> decide
  have h := comparison (step_lift x hx) (i:=2*(i+1)+bit e) (by omega)
  rw [advance _ _ _ _ hi,advance _ _ _ _ hi] at h
  exact h

def upper (x i : ℕ) (e : Bool) :=
  if i < 40 then entry x i e else nominal e + priceN i

theorem upper_le (x i : ℕ) (e : Bool) : upper x i e ≤ nominal e + priceN i := by
  unfold upper
  split
  · exact entry_le _ _ _ (by omega)
  · exact le_rfl

theorem upper_step (x i : ℕ) (e : Bool) (hx : x%3 ≠ 0) :
    maskA x * upper (move x false) i e + maskB x * upper (move x true) i e ≤
      maskWN x * upper x (i+1) e := by
  by_cases hi : i<40
  · rw [upper,upper,ite_eq_left hi,ite_eq_left hi]
    apply (entry_step x i e hx hi).trans
    apply Nat.mul_le_mul_left
    unfold upper
    split
    · exact le_rfl
    · exact entry_le _ _ _ (by omega)
  · have hp : priceN (i+1) = priceN i := by
      rw [priceN,priceN,min_eq_right (show 40 ≤ i+1 by omega),
        min_eq_right (show 40 ≤ i by omega)]
    simp only [upper, ite_eq_right hi, ite_eq_right (show ¬i+1<40 by omega), hp,
      ← Nat.add_mul, mask_sum,le_refl]

#print axioms upper_step
#print axioms entry_zero

end CollatzLocal.TritCube.Path.Fan.Initial
end
