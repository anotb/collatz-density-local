module

public import Level.Count.Comparison.ErrorBands
public import Level.Count.Comparison.ActiveProjection

/-!
# Working at a larger ambient precision

The stopped head comparison may use as many ambient trits as there are
bits in the longest prefix. Projection to the requested precision keeps
exactly the same energy and absolute mean charges.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {m n q D : ℕ} {E R : ℝ}

theorem refHead_proj {A : Finset BWord} (h : q ≤ D) (hc : ∀ u ∈ A, ones u ≤ q) :
    proj q (refHead D A) = fun x => refHead q A (residueReduction h x) := by
  unfold refHead headLaw
  rw [proj_sum q A (fun u => bT D (D - ones u) u (refDensity (D - ones u)))]
  funext x
  refine sum_congr rfl fun u hu => ?_
  have h₀ := hc u hu
  have h₁ : q - ones u + ones u ≤ q := by omega
  rw [Active.proj_bT_total h le_rfl h₀, bT, dite_eq_left (h₁.trans h), bT,
    dite_eq_left h₁, residueReduction_residueReduction]

theorem band_project (hmn : m ≤ n) (hn : n ≤ q) (hq : q ≤ D)
    {F : ResidueGroup D → ℝ} {f : ResidueGroup q → ℝ}
    (h : proj q F = fun x => f (residueReduction hq x)) (hb : BandBound m n F E R) :
    BandBound m n f E R := by
  obtain ⟨G, hg, hz, he, hr⟩ := hb
  let g (y : ResidueGroup q) := G (y.val : ResidueGroup D)
  have heq : G = fun x => g (residueReduction hq x) := by
    funext x
    change G x = G ((residueReduction hq x).val : ResidueGroup D)
    apply through_fixed hq (proj_of_fixed_of_le hn hg)
    rw [residueReduction_natCast, ZMod.natCast_zmod_val]
  have hd : detail m n F = fun x => detail m n f (residueReduction hq x) := by
    rw [← detail_lift, ← h]
    unfold detail
    rw [proj_coarser hn, proj_coarser (hmn.trans hn)]
  rw [heq, proj_lift] at hg hz
  rw [heq] at he
  rw [hd, heq] at hr
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · funext y
    simpa only [residueReduction_natCast, ZMod.natCast_zmod_val] using
      congrFun hg (y.val : ResidueGroup D)
  · funext y
    simpa only [residueReduction_natCast, ZMod.natCast_zmod_val, Pi.zero_apply] using
      congrFun hz (y.val : ResidueGroup D)
  · exact (residueAvg_comp_residueReduction hq (fun y => g y ^ 2)).symm.trans_le he
  · exact (residueAvg_comp_residueReduction hq (fun y => |detail m n f y - g y|)).symm.trans_le hr

private theorem abs_mean (g : ResidueGroup q → ℝ) :
    residueAvg q (fun y => |g y|) ^ 2 ≤ residueAvg q (fun y => g y ^ 2) := by
  have hf (f g : ResidueGroup q → ℝ) :
      residueAvg q (fun y => f y * g y) ^ 2 ≤
        residueAvg q (fun y => f y ^ 2) * residueAvg q (fun y => g y ^ 2) := by
    rw [residueAvg_def, residueAvg_def, residueAvg_def, mul_pow, sq ((3 : ℝ) ^ q)⁻¹,
      mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ f g) (by positivity)
  simpa only [sq_abs, one_mul, one_pow, residueAvg_const] using hf (fun _ => 1) (fun y => |g y|)

theorem band_abs {f : ResidueGroup q → ℝ} (hb : BandBound m n f E R) :
    residueAvg q (fun x => |detail m n f x|) ≤ √E + R := by
  obtain ⟨g, _, _, he, hr⟩ := hb
  have ha : residueAvg q (fun x => |g x|) ≤ √E :=
    Real.le_sqrt_of_sq_le ((abs_mean g).trans he)
  refine (residueAvg_mono (g := fun x => |g x| + |detail m n f x - g x|) ?_).trans
    ((residueAvg_add _ _).trans_le (add_le_add ha hr))
  intro x
  rw [add_comm]
  simpa only [sub_add_cancel] using abs_add_le (detail m n f x - g x) (g x)

end CollatzLocal.Narrow
end
