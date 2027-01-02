module
public import CuspDefs
public import CuspHeader

/-!
# Interpreting the checked gap packets

The low field of a record stores the number of zeroes after the last mark.
Prepending its preceding marks is evaluated by appending one final mark
and shifting, exactly the Horner rule for the inverse numerator. The leading
power in this numerator bounds the duration without storing a second length.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header.Cusp
open CollatzPosDens.Level.FixedTime

variable {D r k h w p n z : ℕ}

private theorem grow {d a : ℕ} (ha : Realizes d r p a) :
    Realizes (d + 1) (r + 1) p (3 ^ r + 2 * a) := by
  obtain ⟨word, hl, hw, hv⟩ := ha
  refine ⟨word ++ [true], by simp [hl], ?_, ?_⟩
  · simpa [ones] using hw
  rw [Joined.append_value, hw, add_comm (3 ^ r)]
  simpa [numerator] using (hv.mul_left 2).add_right (3 ^ r)

private theorem read (r : ℕ) (w z p : ℕ) :
    ∃ d, 2 ^ d ≤ 2 * gaps w r z + 1 ∧ Realizes d r p (gaps w r z) := by
  induction r generalizing z with
  | zero => exact ⟨0, by simp [gaps], [], rfl, rfl, Nat.ModEq.rfl⟩
  | succ r ih =>
    obtain ⟨d, hd, hw⟩ := ih (Nat.shiftRight z w)
    let e := Nat.land z (Nat.sub (Nat.shiftLeft 1 w) 1)
    let a := gaps w r (Nat.shiftRight z w)
    have hv : gaps w (r + 1) z = (3 ^ r + 2 * a) * 2 ^ e := by
      rw [gaps, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
      rfl
    rw [hv]
    refine ⟨d + 1 + e, ?_, (grow hw).shift e⟩
    have ht : 2 ^ d ≤ 3 ^ r + 2 * a := by
      have hs : 0 < 3 ^ r := by positivity
      change 2 ^ d ≤ 2 * a + 1 at hd
      omega
    calc
      2 ^ (d + 1 + e) = 2 * (2 ^ d * 2 ^ e) := by
        rw [pow_add, pow_succ]
        ring
      _ ≤ 2 * ((3 ^ r + 2 * a) * 2 ^ e) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ ht)
      _ ≤ _ := Nat.le_add_right ..

private theorem fit (hv : gaps w r z < 2 ^ D) : Realizes D r p (gaps w r z) := by
  obtain ⟨d, hd, hr⟩ := read r w z p
  have he : 2 ^ d < 2 ^ (D + 1) := by rw [pow_succ]; omega
  exact hr.pad (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he))

private theorem scan_sound {x q : ℕ}
    (hc : scan w r (2 ^ D) (3 ^ p) q n x z = true) :
    ∀ i < n, Realizes D r p (x + q * i) := by
  induction n generalizing z x with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
    intro i hi
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero]
      have he : gaps w r z % 3 ^ p = x := hc.1.2
      rw [← he]
      exact (fit hc.1.1).congr (Nat.mod_modEq _ _).symm
    | succ i =>
      have hr := ih hc.2 i (Nat.lt_of_succ_lt_succ hi)
      rw [Nat.mul_succ, Nat.add_comm (q * i), ← Nat.add_assoc]
      exact hr

theorem Covered.realize (hc : Covered D r k h z p n) :
    ∀ i < n, Realizes D r (k + h) (z % (3 ^ k) + 3 ^ k * (p + i)) := by
  induction hc with
  | @chunk p n w payload ok =>
    intro i hi
    simp only [packet, Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at ok
    rw [Nat.mul_add, ← Nat.add_assoc]
    exact scan_sound ok i hi
  | @join p n m _ _ ih ik =>
    intro i hi
    by_cases hl : i < n
    · exact ih i hl
    rw [show p + i = p + n + (i - n) by omega]
    exact ik _ (by omega)

/-- Adding the quotient of z just permutes the upper h ternary digits. -/
theorem Covered.writes (hc : Covered D r k h z 0 (3 ^ h)) :
    Writes D r k h z := by
  intro i _
  let t := z / (3 ^ k) + i
  have hw := hc.realize (t % (3 ^ h)) (Nat.mod_lt _ (by positivity))
  rw [Nat.zero_add] at hw
  refine hw.congr ?_
  have he : z + 3 ^ k * i = z % (3 ^ k) + 3 ^ k * t := by
    unfold t
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
  rw [he, pow_add]
  exact ((Nat.mod_modEq t (3 ^ h)).mul_left' _).add_left _

#print axioms Covered.writes
end CollatzLocal.Fold.Header.Cusp
end
