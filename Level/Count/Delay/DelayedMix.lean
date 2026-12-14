module

public import Level.Count.Delay.DelayedDrift

/-!
# Convolving a count polynomial with the Walsh rows

The orbit factor for the completed count does not depend on where
the split occurs. The prefix and the signed count polynomial can
therefore be multiplied before taking absolute values.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed
open Finset CollatzPosDens Five Five.Marked
noncomputable section

def kernel (M i l : ℕ) : ℝ := Tilt.D M (i + 1) l / 2

def mixed (P : ℕ → ℂ) (M i j : ℕ) : ℂ :=
  ∑ l ∈ range (M + 1), if l ≤ j then P (j - l) * (kernel M i l : ℂ) else 0

def conv (P : ℕ → ℂ) (k M : ℕ) (Q : ℕ → ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ range (k + 1), ∑ l ∈ range (M + 1), if i + l = j then P i * Q i l else 0

def dyadic (M : ℕ) (b : ZMod (2 ^ 16)) (i l : ℕ) : ℂ :=
  Kraw.countMass M 15 l (b * 3 ^ i)

variable {s u k M : ℕ} {x : ResidueGroup s} {a : ℤ} {t : ℝ}
variable {P : ℕ → ℂ} {Q R : ℕ → ℕ → ℂ} {b : ZMod (2 ^ 16)}

theorem split_entry (x : ResidueGroup s) (k M j : ℕ) :
    entry s (k + M) j x = conv (fun i => entry s k i x) k M
      (fun i l => entry s M l (3 ^ i * (x * 2⁻¹ ^ k))) j := by
  rw [entry, PacketDiscount.split_packet, sum_div, conv]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun l _ => ?_
  split
  · rw [entry, entry, pow_add]
    ring
  · rw [mul_zero, zero_div]

private theorem isolate (hz : ∀ i, k < i → P i = 0) (Q : ℕ → ℕ → ℂ) (l j : ℕ) :
    (∑ i ∈ range (k + 1), if i + l = j then P i * Q i l else 0) =
    if l ≤ j then P (j - l) * Q (j - l) l else 0 := by
  by_cases h : l ≤ j
  · rw [ite_eq_left h, sum_eq_single (j - l)]
    · rw [ite_eq_left (Nat.sub_add_cancel h)]
    · intro i _ hi
      exact ite_eq_right (by omega : i + l ≠ j)
    intro hi
    rw [mem_range] at hi
    rw [ite_eq_left (Nat.sub_add_cancel h), hz _ (by omega), zero_mul]
  rw [ite_eq_right h]
  exact sum_eq_zero fun i _ => ite_eq_right (by omega : i + l ≠ j)

theorem dyadic_eq (hz : ∀ i, k < i → P i = 0) (hm : 16 ≤ M)
    (hb : IsUnit b) (j : ℕ) :
    conv P k M (dyadic M b) j =
    ∑ i ∈ range 16, Kraw.U 15 i (b * 3 ^ j) * mixed P M i j := by
  rw [conv, sum_comm]
  simp_rw [isolate hz, mixed, mul_sum]
  rw [sum_comm (s := range 16)]
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : l ≤ j
  · simp only [ite_eq_left hl]
    rw [dyadic, Kraw.countMass_eq (by omega : 15 + 1 ≤ M) _
      (hb.mul ((Kraw.three_unit _).pow _)), mul_assoc b, ← pow_add, Nat.sub_add_cancel hl,
      mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [kernel, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  simp [hl]

private theorem conv_error {D : ℕ → ℕ → ℝ}
    (he : ∀ i l, ‖Q i l - R i l‖ ≤ D i l) (j : ℕ) :
    ‖conv P k M Q j - conv P k M R j‖ ≤
      ∑ i ∈ range (k + 1), ∑ l ∈ range (M + 1), if i + l = j then ‖P i‖ * D i l else 0 := by
  rw [conv, conv, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  split
  · rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (he i l) (norm_nonneg _)
  · simp

theorem entry_bound (hn : k + M = u + 16) (hm : 16 ≤ M)
    (hx : x = 2 ^ u * (a : ResidueGroup s)) (ha : Odd a)
    (ht : |Five.Marked.angle s u a| ≤ t) (j : ℕ) :
    ‖entry s (k + M) j x‖ ≤
      (∑ i ∈ range 16, ‖Kraw.U 15 i (freq s 16 a * 3 ^ j)‖ *
        ‖mixed (fun q => entry s k q x) M i j‖) +
      ∑ i ∈ range (k + 1), ∑ l ∈ range (M + 1),
        if i + l = j then ‖entry s k i x‖ * drift t k M i l else 0 := by
  let Z := conv (fun q => entry s k q x) k M (dyadic M (freq s 16 a)) j
  rw [split_entry]
  refine (norm_le_norm_sub_add _ Z).trans ?_
  rw [add_comm]
  refine add_le_add ?_ (conv_error (R := dyadic M (freq s 16 a)) (suffix_le hn hm hx ht) _)
  unfold Z
  rw [dyadic_eq (fun i hi => ArcInteger.entry_above x hi) hm (freq_unit s 16 ha)]
  simpa only [norm_mul] using norm_sum_le (range 16) (fun i =>
    Kraw.U 15 i (freq s 16 a * 3 ^ j) * mixed (fun q => entry s k q x) M i j)

theorem row (hn : k + M = u + 16) (hm : 16 ≤ M)
    (hx : x = 2 ^ u * (a : ResidueGroup s)) (ha : Odd a)
    (ht : |Five.Marked.angle s u a| ≤ t) {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∑ j ∈ range (k + M + 1), ‖entry s (k + M) j x‖ * w j ≤
      (∑ i ∈ range 16, ∑ j ∈ range (k + M + 1), ‖Kraw.U 15 i (freq s 16 a * 3 ^ j)‖ *
        (‖mixed (fun q => entry s k q x) M i j‖ * w j)) +
      ∑ i ∈ range (k + 1), ‖entry s k i x‖ * ∑ l ∈ range (M + 1), drift t k M i l * w (i + l) := by
  refine (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (entry_bound hn hm hx ha ht j) (hw j)).trans_eq ?_
  simp only [add_mul, sum_mul, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hj : i + l ∈ range (k + M + 1) :=
    mem_range_succ_iff.mpr (Nat.add_le_add (mem_range_succ_iff.mp hi) (mem_range_succ_iff.mp hl))
  simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left hj, mul_assoc]

end
end CollatzLocal.Narrow.Delayed
end
