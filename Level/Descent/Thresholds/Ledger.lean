module

public import Level.Descent.Density.Limit

/-! Use a separate error for each of the six precision intervals. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

open Filter Topology

variable {F : ℕ → Prop} {A p : ℝ}

theorem one_ledger (hf : Stable F) (ht : Tendsto (average F) atTop (𝓝 p))
    (m : ℕ) (lo : 87000 ≤ m) (hi : m ≤ 112000) :
    5000 * kappa * p ≤ ledger F m 0 + 47000 / ((m : ℝ) + 4999) + 0.0001 := by
  obtain ⟨L,_,hs⟩ := ledger_limit hf lo hi
  have eq : p = L / (5000 * kappa) :=
    tendsto_nhds_unique ht (from_powers hf (along_powers hf hi hs))
  have hp : 0 < kappa := lt_trans (by norm_num) kappa_lower
  rw [eq_div_iff (mul_ne_zero (by norm_num) hp.ne')] at eq
  have lim : L ≤ ledger F m 0 + reserve m 0 := by
    apply le_of_tendsto hs
    refine Eventually.of_forall fun t => ?_
    have hr : 0 ≤ reserve m t := add_nonneg
      (div_nonneg (by norm_num) (by positivity))
      (div_nonneg (by norm_num) (Nat.cast_nonneg _))
    linarith only [hr,ledger_diff hf lo hi (Nat.zero_le t),
      le_abs_self (ledger F m t - ledger F m 0)]
  have hb : (100000000 : ℝ) ≤ stretch 0 := by
    have h : 100000000 ≤ stretch 0 :=
      (show 100000000 ≤ (2 : ℕ) ^ 640 by decide +kernel).trans (stretch_big 0)
    exact_mod_cast h
  have hv : 10000 / (stretch 0 : ℝ) ≤ 0.0001 := by
    rw [div_le_iff₀ (by linarith : 0 < (stretch 0 : ℝ))]
    linarith only [hb]
  rw [reserve,Nat.cast_zero,add_zero] at lim
  linarith only [lim,hv,eq]

theorem ledger_total (hf : Stable F) (ht : Tendsto (average F) atTop (𝓝 p))
    (hb : BandCost F A) :
    30000 * kappa * p ≤ A + 2.782 := by
  have hi := (ledger_start F).trans_le (starting_net hf hb)
  have h0 := one_ledger hf ht 87000 (by decide) (by decide)
  have h1 := one_ledger hf ht 92000 (by decide) (by decide)
  have h2 := one_ledger hf ht 97000 (by decide) (by decide)
  have h3 := one_ledger hf ht 102000 (by decide) (by decide)
  have h4 := one_ledger hf ht 107000 (by decide) (by decide)
  have h5 := one_ledger hf ht 112000 (by decide) (by decide)
  norm_num at h0 h1 h2 h3 h4 h5
  linarith only [hi,h0,h1,h2,h3,h4,h5]

end CollatzLocal.Descent.Record
end
