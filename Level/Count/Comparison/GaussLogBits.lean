module

public import Level.Count.Comparison.GaussLogDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness of directed binary logarithms

For state `(k, y)` the represented natural logarithm is
`k * log 2 + log y - log scale`. A step doubles that quantity up to a
rounding error of known sign. The final mantissa lies in [1, 2] after
rescaling, so an upper bound pays one final unit in the exponent.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss
namespace LogBits

private def Directed (up : Bool) (a b : ℝ) : Prop := if up then b ≤ a else a ≤ b

private theorem Directed.trans {up : Bool} {a b c : ℝ}
    (h : Directed up a b) (g : Directed up b c) : Directed up a c := by
  cases up
  · exact le_trans (show a ≤ b from h) (show b ≤ c from g)
  · exact le_trans (show c ≤ b from g) (show b ≤ a from h)

private theorem Directed.mul {up : Bool} {a b t : ℝ}
    (h : Directed up a b) (ht : 0 ≤ t) : Directed up (t * a) (t * b) := by
  cases up
  · exact mul_le_mul_of_nonneg_left (show a ≤ b from h) ht
  · exact mul_le_mul_of_nonneg_left (show b ≤ a from h) ht

private theorem Directed.shift {up : Bool} {a b c d : ℝ}
    (h : Directed up a b) (eq : c - d = a - b) : Directed up c d := by
  cases up <;> simp [Directed] at h ⊢ <;> linarith only [h, eq]

theorem rounded_up (m : ℕ) {d : ℕ} (hd : 0 < d) : m ≤ rounded true m d * d :=
  (Nat.le_mul_iff_le_left hd).mpr le_rfl

private theorem scale_pos : 0 < scale := by unfold scale; positivity

private theorem rounded_spec (up : Bool) {m d : ℕ} (hd : 0 < d)
    (hlo : scale * d ≤ m) (hhi : m ≤ 2 * scale * d) :
    scale ≤ rounded up m d ∧ rounded up m d ≤ 2 * scale ∧
      Directed up (Real.log (rounded up m d) + Real.log d) (Real.log m) := by
  have hr : scale ≤ rounded up m d := by
    unfold rounded
    split <;> apply (Nat.le_div_iff_mul_le hd).mpr <;> omega
  have hs : rounded up m d ≤ 2 * scale := by
    unfold rounded
    split <;> apply (Nat.div_le_iff_le_mul hd).mpr <;> omega
  refine ⟨hr, hs, ?_⟩
  have hp : 0 < (rounded up m d : ℝ) := Nat.cast_pos.mpr (scale_pos.trans_le hr)
  have hdp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [← Real.log_mul hp.ne' hdp.ne']
  cases up
  · apply Real.log_le_log (by positivity : 0 < (rounded false m d : ℝ) * d)
    exact_mod_cast Nat.div_mul_le_self m d
  · have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr ((Nat.mul_pos scale_pos hd).trans_le hlo)
    apply Real.log_le_log hm
    exact_mod_cast rounded_up m hd

private theorem square_interval {y : ℕ} (hlo : scale ≤ y) (hhi : y ≤ 2 * scale) :
    let b := if 2 * scale * scale ≤ y * y then 1 else 0
    scale * (2 ^ b * scale) ≤ y * y ∧ y * y ≤ 2 * scale * (2 ^ b * scale) := by
  dsimp only
  split
  · rename_i h
    rw [pow_one]
    exact ⟨(show scale * (2 * scale) = 2 * scale * scale by ring).le.trans h,
      Nat.mul_le_mul hhi hhi⟩
  · rename_i h
    rw [pow_zero, one_mul]
    exact ⟨Nat.mul_le_mul hlo hlo, (lt_of_not_ge h).le⟩

private theorem walk_spec (up : Bool) (n k y : ℕ) (hlo : scale ≤ y) (hhi : y ≤ 2 * scale) :
    Directed up ((walk up n k y : ℝ) * Real.log 2)
      (2 ^ n * (k * Real.log 2 + Real.log y - Real.log scale)) := by
  induction n generalizing k y with
  | zero =>
    have hs : 0 < (scale : ℝ) := Nat.cast_pos.mpr scale_pos
    have hl : (scale : ℝ) ≤ y := Nat.cast_le.mpr hlo
    cases up
    · change (k : ℝ) * Real.log 2 ≤ _
      rw [pow_zero, one_mul]
      linarith only [Real.log_le_log hs hl]
    · change _ ≤ (↑(k + 1) : ℝ) * Real.log 2
      have hu : (y : ℝ) ≤ 2 * scale := by exact_mod_cast hhi
      have h := Real.log_le_log (hs.trans_le hl) hu
      rw [Real.log_mul (by norm_num) hs.ne'] at h
      rw [pow_zero, one_mul, Nat.cast_add, Nat.cast_one]
      linarith only [h]
  | succ n ih =>
    let b := if 2 * scale * scale ≤ y * y then 1 else 0
    have hd : 0 < 2 ^ b * scale := Nat.mul_pos (by positivity) scale_pos
    obtain ⟨hl, hu⟩ := square_interval hlo hhi
    obtain ⟨hl', hu', h⟩ := rounded_spec up hd hl hu
    have hs : 0 < (scale : ℝ) := Nat.cast_pos.mpr scale_pos
    have hy : 0 < (y : ℝ) := Nat.cast_pos.mpr (scale_pos.trans_le hlo)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) hs.ne',
      Real.log_pow, Nat.cast_mul, Real.log_mul hy.ne' hy.ne'] at h
    rw [walk, pow_succ, mul_assoc _ (2 : ℝ)]
    refine (ih (2 * k + b) _ hl' hu').trans (Directed.mul ?_ (by positivity))
    apply h.shift
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring

private theorem bits_spec (up : Bool) {x : ℕ} (hx : 0 < x) (n : ℕ) :
    Directed up ((logBits x up n : ℝ) * Real.log 2) (2 ^ n * Real.log x) := by
  let p := Nat.log2 x
  have hl : 2 ^ p ≤ x := by
    rw [show p = Nat.log 2 x from Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 hx.ne'
  have hu : x ≤ 2 * 2 ^ p := by
    rw [show p = Nat.log 2 x from Nat.log2_eq_log_two, ← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
  have hu' : scale * x ≤ 2 * scale * 2 ^ p :=
    (Nat.mul_le_mul_left scale hu).trans_eq (by ring)
  obtain ⟨hl', hu', h⟩ := rounded_spec up (by positivity : 0 < 2 ^ p)
    (Nat.mul_le_mul_left scale hl) hu'
  have hs : 0 < (scale : ℝ) := Nat.cast_pos.mpr scale_pos
  have hx' : 0 < (x : ℝ) := Nat.cast_pos.mpr hx
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul,
    Real.log_mul hs.ne' hx'.ne'] at h
  refine (walk_spec up n p _ hl' hu').trans (Directed.mul ?_ (by positivity))
  exact h.shift (by ring)

end LogBits

theorem logBits_lower {x : ℕ} (hx : 0 < x) (n : ℕ) :
    (logBits x false n : ℝ) * Real.log 2 ≤ 2 ^ n * Real.log x :=
  LogBits.bits_spec false hx n

theorem logBits_upper {x : ℕ} (hx : 0 < x) (n : ℕ) :
    2 ^ n * Real.log x ≤ (logBits x true n : ℝ) * Real.log 2 :=
  LogBits.bits_spec true hx n

end CollatzLocal.Narrow.Gauss
end
