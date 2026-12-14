module

public import Level.Count.Arc.ArcDiscount
public import Level.Count.Power.PowerCut
public import Level.Five.HarperData

/-!
# Removing the real phase from a final packet

The phase replacement is paid at each count of the suffix. Its cost
uses the first moment of the offset in the same count class, and is
always bounded by twice the mass of the class.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open Binary Five Five.Marked FourRoute.Harper
noncomputable section

def offsets (m l : ℕ) := ∑ w ∈ part m l, (boff w : ℝ)

private theorem offsets_zero (m : ℕ) : offsets m 0 = 0 := by
  induction m with
  | zero => simp [offsets, part, sum_filter, allWords, boff]
  | succ m ih =>
    have hf (w : BWord) : ones (false :: w) = ones w := by simp [ones]
    have ht (w : BWord) : ones (true :: w) = ones w + 1 := by simp [ones]
    have ho (w : BWord) : (boff (false :: w) : ℝ) = 1 / 2 * (boff w : ℝ) :=
      by norm_num [boff]
    rw [offsets, part, sum_filter, Kraw.sum_words_cons]
    simp only [hf, ht, ho, Nat.succ_ne_zero, ↓reduceIte, sum_const_zero, add_zero]
    rw [← sum_filter, ← mul_sum]
    change 1 / 2 * offsets m 0 = 0
    rw [ih, mul_zero]

private theorem offsets_step (m l : ℕ) :
    offsets (m+1) (l+1) =
      1/2 * offsets m (l+1) + ((m.choose l : ℝ) * (1/2) + 3/2 * offsets m l) := by
  have hf (w : BWord) : ones (false :: w) = ones w := by simp [ones]
  have ht (w : BWord) : ones (true :: w) = ones w + 1 := by simp [ones]
  have h₀ (w : BWord) : (boff (false :: w) : ℝ) = 1 / 2 * (boff w : ℝ) :=
    by norm_num [boff]
  have h₁ (w : BWord) : (boff (true :: w) : ℝ) = 1 / 2 + 3 / 2 * (boff w : ℝ) :=
    by norm_num [boff]
  rw [offsets, part, sum_filter, Kraw.sum_words_cons]
  simp only [hf, ht, h₀, h₁, Nat.add_right_cancel_iff]
  rw [← sum_filter, ← sum_filter, sum_add_distrib, sum_const, nsmul_eq_mul, bin_card,
    ← mul_sum, ← mul_sum]
  rfl

theorem offsets_le (m l : ℕ) : offsets m l ≤ (ball m l : ℝ) := by
  induction m generalizing l with
  | zero =>
    have he : offsets 0 l = 0 := by simp [offsets, part, sum_filter, allWords, boff]
    rw [he]
    positivity
  | succ m ih =>
    cases l with
    | zero => rw [offsets_zero, ball_zero, Nat.cast_zero]
    | succ l =>
      have h := ih (l + 1)
      rw [offsets_step, ball_succ, ball_next, Nat.cast_add, Nat.cast_add]
      rw [ball_next, Nat.cast_add] at h
      linarith only [h, ih l]

def drift (t : ℝ) (k M i l : ℕ) : ℝ :=
  min (2 * Swap.p M l) (t * 3^i / 2^k * (ball M l : ℝ) / 2^M)

variable {s u k M i : ℕ} {x : ResidueGroup s} {a : ℤ} {t : ℝ}

private theorem phase_split (hn : k+M = u+16) (hm : 16 ≤ M)
    (hx : x = 2^u * (a : ResidueGroup s)) (i : ℕ) {v : BWord} (hv : v.length = M) :
    prefixPhase s M (3^i * (x * 2⁻¹^k)) v =
    Swap.rotation (Five.Marked.angle s u a * 3^i / 2^k) v *
      ZMod.stdAddChar (freq s 16 a * 3^i * (num v : ZMod (2^16))) := by
  have h (z : ResidueGroup s) : 2^u * z * 2⁻¹^k = 2^(u-k) * z := by
    conv => lhs; rw [show u = u-k+k by omega, pow_add]
    rw [mul_right_comm _ z, mul_assoc _ (2^k), two_pow_mul_inv_two_pow, mul_one]
  have he : 3^i * (x * 2⁻¹^k) = 2^(u-k) * ((3^i*a : ℤ) : ResidueGroup s) := by
    rw [hx, h, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  have ha' : Five.Marked.angle s (u-k) (3^i*a) = Five.Marked.angle s u a * 3^i / 2^k := by
    rw [Five.Marked.angle, Five.Marked.angle, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    conv => rhs; rw [show u = u-k+k by omega, pow_add]
    field_simp
  have hb' : freq s 16 (3^i*a) = freq s 16 a * 3^i := by
    rw [freq, freq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  rw [prefixPhase_eq (by omega : M = u-k+16) he hv, ha', hb']

private theorem rotation_le (c : ℝ) (v : BWord) :
    ‖Swap.rotation c v - 1‖ ≤ |c| * (boff v : ℝ) := by
  rw [Swap.rotation]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (boff v : ℝ) from Rat.cast_nonneg.mpr (boff_nonneg v))]

theorem suffix_le (hn : k+M = u+16) (hm : 16 ≤ M)
    (hx : x = 2^u * (a : ResidueGroup s)) (ht : |Five.Marked.angle s u a| ≤ t) (i l : ℕ) :
    ‖entry s M l (3^i * (x * 2⁻¹^k)) - Kraw.countMass M 15 l (freq s 16 a * 3^i)‖ ≤
      drift t k M i l := by
  let y := 3^i * (x * 2⁻¹^k)
  let z (v : BWord) := ZMod.stdAddChar (freq s 16 a * 3^i * (num v : ZMod (2^16)))
  have he : ‖entry s M l y - Kraw.countMass M 15 l (freq s 16 a * 3^i)‖ ≤
      (∑ v ∈ part M l, ‖prefixPhase s M y v - z v‖) / 2^M := by
    rw [entry, packet, Kraw.countMass, ← div_eq_inv_mul, ← sub_div, ← sum_sub_distrib,
      norm_div, norm_pow, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  refine he.trans (le_min ?_ ?_)
  · rw [Swap.p, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      _ ≤ ∑ _v ∈ part M l, (2:ℝ) := sum_le_sum fun v _ => by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_prefixPhase, show ‖z v‖ = 1 from AddChar.norm_apply _ _]
        norm_num
      _ = _ := by rw [sum_const, nsmul_eq_mul, part, bin_card, mul_comm]
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hab : |Five.Marked.angle s u a * 3^i / 2^k| ≤ t * 3^i / 2^k := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2^k),
        abs_of_pos (by positivity : (0 : ℝ) < 3^i)]
      gcongr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (offsets_le M l)
      ((abs_nonneg _).trans hab))
    rw [offsets, mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [show prefixPhase s M y v = _ from phase_split hn hm hx i
      (mem_allWords.mp (mem_filter.mp hv).1)]
    change ‖Swap.rotation _ v * z v - z v‖ ≤ _
    rw [← sub_one_mul, norm_mul, show ‖z v‖ = 1 from AddChar.norm_apply _ _, mul_one]
    exact (rotation_le _ _).trans (mul_le_mul_of_nonneg_right hab
      (Rat.cast_nonneg.mpr (boff_nonneg v)))

end
end CollatzLocal.Narrow.Delayed
end
