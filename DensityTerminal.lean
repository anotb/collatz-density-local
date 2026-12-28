module

public import ResetTerminal
public import DensityClip
public import DensityWide

/-!
# A simultaneous approximation to the continuation densities

There are eighteen short bands and 561 later ones. Restoring the
constant coefficient adds one to the mean square. Every lower trit
depth uses the projection of this one eighty-million-trit function.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

private theorem mean_at_zero {D : ℕ} (f : ResidueGroup D → ℝ) (x : ResidueGroup D) :
    proj 0 f x = residueAvg D f := by
  have hz (z : ResidueGroup D) :
      residueReduction (Nat.zero_le D) z = residueReduction (Nat.zero_le D) x := by
    have : Subsingleton (ResidueGroup 0) := inferInstanceAs (Subsingleton (ZMod 1))
    exact Subsingleton.elim _ _
  rw [proj_eq_fiberAvg (Nat.zero_le D), fiberAvg, three_zpow_sub_eq_inv (Nat.zero_le D),
    Nat.sub_zero, residueAvg_def, filter_true_of_mem (fun z _ => hz z)]

def SharpApproximation (D : ℕ) : Prop :=
  ∃ Z : ResidueGroup D → ℝ, residueAvg D (fun y => Z y ^ 2) ≤ 7995 ∧
    residueAvg D (fun y => |refDensity D y - Z y|) ≤ 29106 / 10^15

theorem SharpApproximation.weaken {D : ℕ} (h : SharpApproximation D) : Approximation D := by
  obtain ⟨Z, h₂, h₁⟩ := h
  exact ⟨Z, h₂.trans (by norm_num), h₁.trans (by norm_num)⟩

private theorem restore {D : ℕ}
    (h : BandBound 0 D (refDensity D) (7980 + 14)
      (2 * (1 / 2^36) + 561 * (2 * (2 / 2^60)))) :
    SharpApproximation D := by
  obtain ⟨g, _, hz, he, hr⟩ := h
  refine ⟨fun y => g y + 1, ?_, ?_⟩
  · have hg : residueAvg D g = 0 := by rw [← mean_at_zero g 0, hz]; rfl
    have hs (y : ResidueGroup D) : (g y + 1) ^ 2 = g y ^ 2 + (g y + g y) + 1 := by ring
    simp only [hs, residueAvg_add, residueAvg_const, hg]
    linarith only [he]
  have hd (y : ResidueGroup D) : refDensity D y - (g y + 1) = detail 0 D (refDensity D) y - g y := by
    rw [detail, proj_eq_of_le (le_refl D), mean_at_zero, residueAvg_refDensity]
    ring
  simp only [hd]
  exact hr.trans (by norm_num)

theorem density_bounds :
    SharpApproximation 80000000 :=
  restore ((Density.short checked_profile (by decide : 10000 ≤ 80000000)).join
    (by decide) (by decide : 1200 ≤ 80000000) (Density.wide checked_profile le_rfl))

theorem approximation : Approximation 80000000 := density_bounds.weaken

theorem terminal_of_bookings (hm : MiddleBookings) : Terminal 1959 120 :=
  terminal_of_middle approximation hm

#print axioms density_bounds
#print axioms approximation
#print axioms terminal_of_bookings

end CollatzLocal.Narrow.Fourth
end

