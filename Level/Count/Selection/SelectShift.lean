module

public import Level.Count.Selection.SelectFourier
public import Level.Count.Selection.SelectFactor

/-!
# Cancelling the cylinder factor at every count

The full density and every component histogram are supported on the
same native cylinder. The corresponding Fourier amplitudes have the
same factor after the change of coordinates.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {a n D H p r : ℕ}

theorem select_shifted_amp (ha : a ≤ n) (hn : n ≤ D)
    (I : Finset ℕ) (V : ℕ → Finset BWord) (c : ℝ) (T : ∀ d, ResidueGroup (D + p - d) → ℝ)
    (z : ℕ → ℝ) (ξ : ResidueGroup a)
    (hI : ∀ j ∈ I, j ≤ D + p)
    (hV : ∀ j ∈ I, ∀ w ∈ V j, w.length = H ∧ ones w = j ∧
      p ≤ ones w ∧ headResidue p w = ↑(r : ℕ))
    (hT : ∀ j ∈ I, ‖afterHead (D + p) H T
      (3 ^ (D - a) * (ξ.val : ResidueGroup (D + p))) j‖ ≤ z j) :
    errorAmp (fun x : ResidueGroup D =>
        selectGrouped (D + p) I V c T (↑(r + 3 ^ p * x.val : ℕ)))
        (3 ^ (D - a) * (ξ.val : ResidueGroup D)) ≤
      ∑ j ∈ I, z j * errorAmp (fun x : ResidueGroup n =>
        c * headDensity (n + p) H (V j) j (↑(r + 3 ^ p * x.val : ℕ)))
        (3 ^ (n - a) * (ξ.val : ResidueGroup n)) := by
  let η : ResidueGroup (a + p) := ↑ξ.val
  have he : η.val = ξ.val := ZMod.val_natCast_of_lt
    ((val_lt_three_pow ξ).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right a p)))
  have hU := select_grouped_amp (Nat.add_le_add_right ha p) (Nat.add_le_add_right hn p)
    I V c T z η hI (H := H)
    (fun j hj w hw => ⟨(hV j hj w hw).1, (hV j hj w hw).2.1⟩)
    (by simpa only [he, Nat.add_sub_add_right] using hT)
  simp only [he, Nat.add_sub_add_right] at hU
  have hs (y : ResidueGroup (D + p)) (hy : selectGrouped (D + p) I V c T y ≠ 0) :
      residueReduction (Nat.le_add_left p D) y = ↑(r : ℕ) :=
    select_grouped_support (I := I) (V := V) (Nat.le_add_left p D)
      (fun j hj w hw => (hV j hj w hw).2.2) c T hy
  rw [select_fiber_amp_lift (selectGrouped (D + p) I V c T) hs ξ]
  refine (mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ 3 ^ p)).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hc (y : ResidueGroup (n + p)) (hy : c * headDensity (n + p) H (V j) j y ≠ 0) :
      residueReduction (Nat.le_add_left p n) y = ↑(r : ℕ) :=
    select_density_support _ (fun w hw => (hV j hj w hw).2.2.2) hy
  rw [select_fiber_amp_lift (fun y => c * headDensity (n + p) H (V j) j y) hc ξ,
    mul_left_comm]

end CollatzLocal.Narrow
end
