module

public import WideTerminal
public import Level.Five.GateNarrowRelaxRenewal

/-!
# The cost of unobserved trits at a prescribed receiver

Taking the renewal estimate with an empty stopping prefix controls
the total variation of a continuation law. At each time the initial
parent histogram lies between zero and .376. Centering it at .188
uses the full factor of two from the variation estimate.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Score

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active Renew

set_option exponentiation.threshold 4000
set_option maxRecDepth 8192
attribute [local irreducible] family fine

variable {A : Finset BWord} {α : BWord → ℝ} {t m n q : ℕ}

private theorem reference (h : m ≤ q) :
    proj m (refDensity q) = fun x => refDensity m (residueReduction h x) := by
  simpa only [root_ref] using refHead_proj (A := {[]}) h (by simp)

private theorem variation_down {D : ℕ} (h : m ≤ n) (hn : n ≤ q) (hq : q ≤ D) :
    projectionVariation m n (refDensity q) = projectionVariation m n (refDensity D) := by
  have hd : detail m n (refDensity D) =
      fun x => detail m n (refDensity q) (residueReduction hq x) := by
    rw [← detail_lift, ← reference hq]
    unfold detail
    rw [proj_coarser hn,proj_coarser (h.trans hn)]
  rw [projectionVariation,projectionVariation,hd]
  exact congrArg (fun z : ℝ => z / 2) (residueAvg_comp_residueReduction hq
    (fun y => |detail m n (refDensity q) y|)).symm

private theorem variation (h : m ≤ n) (hu : n ≤ m+320) (hn : n ≤ q) :
    projectionVariation m n (refDensity q) ≤ Relax.Account.V m := by
  let D := q + 2500
  have hq : q ≤ D := by unfold D;omega
  have hs := Relax.Assessment.Ledger.valid Relax.Account.ledger
    (Relax.Assessment.verify checked_profile) m D (by unfold D;omega) _ (root_front _)
  rw [root_ref] at hs
  have ht := (variation_short h hu _).trans hs
  exact (variation_down h hn hq).trans_le ht

private theorem pairing {f : ResidueGroup q → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 0.376)
    (h : m ≤ n) (hu : n ≤ m+320) (hn : n ≤ q) :
    residueAvg q (fun x => f x * proj m (refDensity q) x) -
      residueAvg q (fun x => f x * proj n (refDensity q) x) ≤
      0.376 * Relax.Account.V m := by
  let g := detail m n (refDensity q)
  have hp (x : ResidueGroup q) :
      f x * proj m (refDensity q) x - f x * proj n (refDensity q) x ≤
      0.188 * |g x| - 0.188 * g x := by
    rw [show f x * proj m (refDensity q) x - f x * proj n (refDensity q) x =
      -f x * g x by unfold g detail;ring]
    rcases le_total 0 (g x) with ha | ha
    · rw [abs_of_nonneg ha,sub_self]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf x).1) ha
    rw [abs_of_nonpos ha]
    linarith only [mul_le_mul_of_nonpos_right (hf x).2 ha]
  have ht := variation h hu hn
  rw [projectionVariation] at ht
  have hs := residueAvg_mono hp
  rw [residueAvg_sub,residueAvg_sub,select_avg_scale,select_avg_scale,
    show residueAvg q g = 0 from residueAvg_detail _ _ _] at hs
  unfold g at hs
  linarith only [ht,hs]

noncomputable def mass (A : Finset BWord) (α : BWord → ℝ) (t m : ℕ) :=
  ∑ u ∈ A, Active.scale * α u * Active.continuation t m u

theorem projected (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hm : m ≤ 356) :
    mass A α t m = proj (m + 2044) (fine A α) t :=
  (fine_proj hA α t m hm).symm

private theorem as_hist (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hm : m ≤ 356) :
    mass A α t m = ∑ S ∈ window 0, residueAvg 356
      (fun x => hist A α t 0 356 S x * proj m (refDensity 356) x) := by
  rw [hist_pair_sum hA α t (by decide : 0 ≤ 256) 356
    (fun _ => proj m (refDensity 356)),family, reference hm]
  refine sum_congr rfl fun u _ => ?_
  simp only [Active.continuation,residueReduction_intCast,mul_assoc]

theorem loss_weighted (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t)
    (h : m ≤ n) (hu : n ≤ m+320) (hn : n ≤ 356) :
    mass A α t m - mass A α t n ≤ 51.136 * Relax.Account.V m := by
  rw [as_hist hA α t (h.trans hn),as_hist hA α t hn, ← sum_sub_distrib]
  have hq : 356 ≤ nextQ 0 := first_q.symm.trans_le (cur_le_next (by decide))
  have H (S : ℕ) := pairing (f := hist A α t 0 356 S)
    (fun x => ⟨hist_nonneg hα (by decide) _ _ S x,hist_cap hA hα ht (by decide) hq S x⟩)
    h hu hn
  refine (sum_le_sum (s := window 0) (fun S _ => H S)).trans_eq ?_
  rw [sum_const,first_size,nsmul_eq_mul]
  push_cast
  ring

theorem loss (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t)
    (h : m ≤ n) (hu : n ≤ m+320) (hn : n ≤ 356) :
    mass A α t m - mass A α t n ≤ 51.136 * Relax.Account.V m := by
  have he (k : ℕ) : mass A (extendWeight A α) t k = mass A α t k :=
    sum_congr rfl fun u hu => by rw [extendWeight_eq hA α hu (List.prefix_refl _)]
  simpa only [he] using loss_weighted hA (extendWeight_weighted hA hα) ht h hu hn

#print axioms projected
#print axioms loss_weighted
#print axioms loss

end CollatzLocal.Narrow.Fourth.Score
end
