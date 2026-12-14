module

public import Level.Count.Comparison.GaussGridDefs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Certificates for the three exponential factors

The right endpoint is checked directly, so that the certificate for the
first mesh point is independent of subsequent fixed point arithmetic.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss.Grid

def Encloses (l u : ℕ) (x : ℝ) : Prop :=
  (l : ℝ) ≤ scale * x ∧ scale * x ≤ u

theorem scale_pos : 0 < scale := by decide +kernel

theorem cast_scale_pos : 0 < (scale : ℝ) := by exact_mod_cast scale_pos

private theorem exp_enclosure {l u : ℕ} {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : |x| ≤ 1)
    (check :
      let p := ∑ k ∈ Finset.range n, x ^ k / k.factorial
      let r := |x| ^ n * (n.succ / (n.factorial * n))
      (l : ℝ) ≤ scale * (p - r) ∧ scale * (p + r) ≤ u) :
    Encloses l u (Real.exp x) := by
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp (Real.exp_bound hx hn)
  exact ⟨check.1.trans (mul_le_mul_of_nonneg_left (sub_le_comm.mp h₂) cast_scale_pos.le),
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp h₁) cast_scale_pos.le).trans check.2⟩

set_option maxHeartbeats 800000 in
-- The endpoint needs fourteen rational Taylor terms at 128-bit precision.
theorem start_exp : Encloses start.a start.b (Real.exp (-(56 * (1 / 2048)))) := by
  refine exp_enclosure (n := 14) (by decide) (by norm_num) ?_
  norm_num [start, scale]

theorem step_exp : Encloses stepLo stepHi (Real.exp ((1 / 2048) ^ 2)) := by
  refine exp_enclosure (n := 6) (by decide) (by norm_num) ?_
  norm_num [stepLo, stepHi, scale]

theorem edge_exp : Encloses edgeLo edgeHi (Real.exp (-((1 / 2048) ^ 2) / 2)) := by
  refine exp_enclosure (n := 6) (by decide) (by norm_num) ?_
  norm_num [edgeLo, edgeHi, scale]

/-! ## Outward rounding at fixed scale -/

private theorem round_down {m d : ℕ} {x : ℝ} (hd : 0 < d) (h : (m : ℝ) ≤ x * d) :
    ((m / d : ℕ) : ℝ) ≤ x := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hd)
  exact (show ((m / d : ℕ) : ℝ) * d ≤ (m : ℝ) by
    exact_mod_cast Nat.div_mul_le_self m d).trans h

private theorem round_up {m d : ℕ} {x : ℝ} (hd : 0 < d) (h : x * d ≤ (m : ℝ)) :
    x ≤ (up m d : ℝ) := by
  have hm : m ≤ up m d * d := (Nat.le_mul_iff_le_left hd).mpr le_rfl
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hd)
  exact h.trans (by exact_mod_cast hm)

variable {a b c d : ℕ} {x y : ℝ}

private theorem lower_mul (hx : Encloses a b x) (hy : Encloses c d y) :
    (a : ℝ) * c ≤ (scale * x) * (scale * y) :=
  mul_le_mul hx.1 hy.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hx.1)

private theorem upper_mul (hx : Encloses a b x) (hy : Encloses c d y) :
    (scale * x) * (scale * y) ≤ (b : ℝ) * d :=
  mul_le_mul hx.2 hy.2 ((Nat.cast_nonneg _).trans hy.1) (Nat.cast_nonneg _)

theorem Encloses.mul (hx : Encloses a b x) (hy : Encloses c d y) :
    Encloses (a * c / scale) (up (b * d) scale) (x * y) := by
  have e : (scale : ℝ) * (x * y) * scale = (scale * x) * (scale * y) := by ring
  constructor
  · apply round_down scale_pos
    rw [e, Nat.cast_mul]
    exact lower_mul hx hy
  · apply round_up scale_pos
    rw [e, Nat.cast_mul]
    exact upper_mul hx hy

private theorem Encloses.sub (hx : Encloses a b x) (hy : Encloses c d y) (h : y ≤ x) :
    Encloses (a - d) (b - c) (x - y) := by
  have hm := mul_le_mul_of_nonneg_left h cast_scale_pos.le
  have hcb : c ≤ b := by exact_mod_cast (hy.1.trans hm).trans hx.2
  unfold Encloses
  rw [mul_sub, Nat.cast_sub hcb]
  refine ⟨?_, sub_le_sub hx.2 hy.1⟩
  rcases le_total d a with hda | had
  · rw [Nat.cast_sub hda]
    exact sub_le_sub hx.1 hy.2
  · rw [Nat.sub_eq_zero_of_le had, Nat.cast_zero]
    exact sub_nonneg.mpr hm

private theorem Encloses.ratio (hx : Encloses a b x) (hd : 0 < d) :
    Encloses (2048 * a / d) (up (2048 * b) d) (x / ((d : ℝ) / 2048)) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have e : (scale : ℝ) * (x / ((d : ℝ) / 2048)) * d = 2048 * (scale * x) := by
    rw [div_div_eq_mul_div, ← mul_div_assoc, div_mul_cancel₀ _ hd'.ne']
    ring
  constructor
  · apply round_down hd
    rw [e, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hx.1 (by norm_num)
  · apply round_up hd
    rw [e, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hx.2 (by norm_num)

noncomputable def coord (i : ℕ) : ℝ := ((i : ℝ) - 12288) / 2048

theorem coord_succ (i : ℕ) : coord (i + 1) = coord i + 1 / 2048 := by
  unfold coord
  push_cast
  ring

theorem exp_next {i : ℕ} (he : Encloses a b (Real.exp (-(coord (i + 1) * (1 / 2048))))) :
    Encloses (a * stepLo / scale) (up (b * stepHi) scale)
      (Real.exp (-(coord i * (1 / 2048)))) := by
  have e : -(coord i * (1 / 2048)) =
      -(coord (i + 1) * (1 / 2048)) + (1 / 2048) ^ 2 := by
    rw [coord_succ]
    ring
  rw [e, Real.exp_add]
  exact he.mul step_exp

/-- Enclose the elementary integral of exp(-x·t) over a mesh step.
Subtraction reverses the two input bounds on the positive half-axis. -/
theorem strip_bounds {i : ℕ} (he : Encloses a b (Real.exp (-(coord i * (1 / 2048))))) :
    Encloses (stripLo i a b) (stripHi i a b)
      (if coord i = 0 then 1 / 2048
       else (1 - Real.exp (-(coord i * (1 / 2048)))) / coord i) := by
  have one : Encloses scale scale 1 := by simp [Encloses]
  rcases lt_trichotomy i 12288 with hi | hi | hi
  · have hi' : (i : ℝ) < 12288 := by exact_mod_cast hi
    have hc : coord i < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hi') (by norm_num)
    have hp := Real.one_le_exp_iff.mpr
      (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hc.le (by norm_num : (0 : ℝ) ≤ 1 / 2048)))
    have h := (he.sub one hp).ratio (Nat.sub_pos_of_lt hi)
    have e : ((12288 - i : ℕ) : ℝ) / 2048 = -coord i := by
      rw [Nat.cast_sub hi.le, Nat.cast_ofNat, coord]
      ring
    rw [e, div_neg_eq_neg_div, ← neg_div, neg_sub] at h
    simpa only [stripLo, stripHi, ite_eq_right hi.ne,
      ite_eq_right (not_lt_of_ge hi.le), ite_eq_right hc.ne] using h
  · subst i
    norm_num [coord, stripLo, stripHi, Encloses, scale]
  · have hi' : (12288 : ℝ) < i := by exact_mod_cast hi
    have hc : 0 < coord i := div_pos (sub_pos.mpr hi') (by norm_num)
    have hp := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hc.le (by norm_num : (0 : ℝ) ≤ 1 / 2048)))
    have h := (one.sub he hp).ratio (Nat.sub_pos_of_lt hi)
    have e : ((i - 12288 : ℕ) : ℝ) / 2048 = coord i := by
      rw [Nat.cast_sub hi.le, Nat.cast_ofNat, coord]
    rw [e] at h
    simpa only [stripLo, stripHi, ite_eq_right hi.ne',
      ite_eq_left hi, ite_eq_right hc.ne'] using h

/-- Round just once after the two weighted products. -/
theorem ratio_next {l u j k : ℕ} {z r : ℝ}
    (hx : Encloses a b x) (hy : Encloses l u y) (hz : Encloses j k z)
    (hr : (z + x * y) * Real.exp (-((1 / 2048) ^ 2) / 2) ≤ r ∧
      r ≤ z + x * y * Real.exp (-((1 / 2048) ^ 2) / 2)) :
    Encloses ((j * scale + a * l) * edgeLo / (scale * scale))
      (k + up (b * u * edgeHi) (scale * scale)) r := by
  have hscale := Nat.mul_pos scale_pos scale_pos
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hr.1 cast_scale_pos.le)
    apply round_down hscale
    have h := add_le_add (mul_le_mul_of_nonneg_right hz.1 cast_scale_pos.le) (lower_mul hx hy)
    have hp : 0 ≤ (j : ℝ) * scale + (a : ℝ) * l := by positivity
    push_cast
    refine (mul_le_mul h edge_exp.1 (Nat.cast_nonneg _) (hp.trans h)).trans_eq ?_
    ring
  · refine (mul_le_mul_of_nonneg_left hr.2 cast_scale_pos.le).trans ?_
    rw [mul_add, Nat.cast_add]
    refine add_le_add hz.2 (round_up hscale ?_)
    have hp : 0 ≤ (b : ℝ) * u := by positivity
    push_cast
    refine le_trans (le_of_eq ?_) (mul_le_mul (upper_mul hx hy) edge_exp.2
      ((Nat.cast_nonneg _).trans edge_exp.1) hp)
    ring

/-- Four fine steps descend one cell of the table. -/
def four (s : Grid) (i : ℕ) : Grid :=
  (((s.step (4 * i + 3)).step (4 * i + 2)).step (4 * i + 1)).step (4 * i)

end CollatzLocal.Narrow.Gauss.Grid
end
