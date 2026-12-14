module

public import Level.Count.Shift.WalshCapsDefs

/-!
# Local excess along the odd dyadic orbit

The squared-radius test bounds each Walsh amplitude to within one
millionth. The positive part is evaluated by natural subtraction.
Any interval of length 288 lies inside ten consecutive blocks of 32,
including intervals crossing the end of the orbit.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit.Caps
open Finset Five.Kraw

variable {T R : Packed} {i : ℕ}

private theorem norm_bound {v : ℂ} {p : Pair} {r : ℕ} (h : Fit 15 v p)
    (hr : p.sq ≤ (r * 100000000000000) ^ 2) :
    ‖v‖ ≤ ((r : ℝ) + 1) / 1000000 := by
  have hr' : (p.sq : ℝ) ≤ ((r : ℝ) * 100000000000000) ^ 2 := by exact_mod_cast hr
  have hp : ‖p.val‖ ≤ (r : ℝ) / 1000000 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Pair.norm_sq]
    refine (div_le_div_of_nonneg_right hr' (sq_nonneg _)).trans_eq ?_
    rw [scale, Nat.cast_ofNat]
    ring
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h.2 hp).trans ?_)
  rw [scale, Nat.cast_ofNat]
  linarith

private theorem excess_bound {v : ℝ} {r : ℕ} (hv : v ≤ ((r : ℝ) + 1) / 1000000) (t : ℕ) :
    max 0 (v - (t : ℝ) / 1000) ≤ ((r + 1 - 1000 * t : ℕ) : ℝ) / 1000000 := by
  refine max_le (by positivity) ?_
  have h : (r : ℝ) + 1 ≤ ((r + 1 - 1000 * t : ℕ) : ℝ) + 1000 * t := by
    exact_mod_cast (show r + 1 ≤ r + 1 - 1000 * t + 1000 * t by omega)
  linarith only [hv, h]

private theorem local_bound (rows : RangeTests (rowTest T) 2048)
    (roots : RangeTests (rootTest T R) 16384) (hi : i < 3) (t j : ℕ) :
    max 0 (‖coef 15 i (slot 15 j)‖ - (t : ℝ) / 1000) ≤
      (excess R i t (j % 16384) : ℝ) / 1000000 := by
  have hj : j % 16384 < 16384 := Nat.mod_lt _ (by decide)
  have h : (atNat (resume T 3 i) (j % 16384)).sq ≤
      (radius R i (j % 16384) * 100000000000000) ^ 2 :=
    of_decide_eq_true (roots i hi _ (Nat.zero_le _) hj)
  rw [atNat_eq, resume_eq rows 3 hi hj, fastApprox_eq] at h
  have hf := approx_fit (by decide : 15 ≤ 15) i (j % period 15)
  rw [slot_mod (by decide : 15 ≤ 15)] at hf
  exact excess_bound (norm_bound hf h) t

private theorem flatten (f : ℕ → ℕ) (n : ℕ) :
    ∑ r ∈ range n, ∑ l ∈ range 32, f (32 * r + l) = ∑ j ∈ range (32 * n), f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]

private theorem window_eq (R : Packed) (i t b : ℕ) :
    window R i t b = ∑ l ∈ range 320, excess R i t ((32 * b + l) % 16384) := by
  rw [window, acc_eq, show 320 = 32 * 10 by decide, ← flatten]
  refine sum_congr rfl fun k _ => ?_
  rw [atNat_eq, block, acc_eq]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  rw [show (32 * b + (32 * k + l)) % 16384 = 32 * ((b + k) % 512) + l by omega]

private theorem covered {j t c : ℕ} (hj : j < 16384)
    (test : ∀ b < 512, window R i t b ≤ 1000 * c) :
    ∑ l ∈ range 288, excess R i t ((j + l) % 16384) ≤ 1000 * c := by
  let g (l : ℕ) := j % 32 + l
  let f (l : ℕ) := excess R i t ((32 * (j / 32) + l) % 16384)
  have hsub : (range 288).image g ⊆ range 320 := by
    intro k hk
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
    rw [mem_range] at hl ⊢
    dsimp only [g]
    omega
  have h := test (j / 32) (by omega)
  rw [window_eq] at h
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f := f) hsub
    (fun _ _ _ => Nat.zero_le _)).trans h)
  rw [sum_image (show Set.InjOn g _ from fun _ _ _ _ heq => Nat.add_left_cancel heq)]
  refine le_of_eq (sum_congr rfl fun l _ => ?_)
  dsimp only [f, g]
  rw [show 32 * (j / 32) + (j % 32 + l) = j + l by omega]

theorem bound (rows : RangeTests (rowTest T) 2048) (roots : RangeTests (rootTest T R) 16384)
    (hi : i < 3) {b : Ring16} (hb : IsUnit b) {t c : ℕ}
    (test : ∀ k < 512, window R i t k ≤ 1000 * c) :
    ∑ j ∈ range 288, max 0 (‖U 15 i (b * 3 ^ j)‖ - (t : ℝ) / 1000) ≤ (c : ℝ) / 1000 := by
  obtain ⟨j, hj, he⟩ := energy_shift hb i
  simp only [he]
  refine (sum_le_sum (fun l _ => local_bound rows roots hi t (j + l))).trans ?_
  rw [← sum_div, ← Nat.cast_sum]
  have hu := (Nat.cast_le (α := ℝ)).mpr (covered hj test)
  refine (div_le_div_of_nonneg_right hu (by norm_num : (0 : ℝ) ≤ 1000000)).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  ring

end CollatzLocal.Narrow.Orbit.Caps
end
