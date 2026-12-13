module

public import Level.Descent.Thresholds.Small
public import Level.Descent.Thresholds.Table

/-! Only small receivers that pass a finite parity test can lower the convergence bound. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

open Topology Filter

/-- The slope test uses shortcut steps. The test for reaching 1 uses ordinary steps. -/
def unresolved (L D : ℕ) : Finset ℕ :=
  (Ico 8192 (2 ^ 640)).filter fun z =>
    z % 2 = 1 ∧ z % 3 ≠ 0 ∧ Above 27 43 L z ∧ lands D z = false

theorem counterexample_budget (L D : ℕ) : BandCost (fun x => ¬Settles x)
    (0.011 + (charge 636 + fee 13 * harm (unresolved L D))) := by
  intro S h
  apply capture (by decide) (by decide)
  intro x hx
  obtain ⟨ho,hl,hu,hf⟩ := h _ hx
  have hn (i : ℕ) : ¬ Settles (advance x i) :=
    fun h => hf (visit_from (G := fun y => y = 1) i h)
  have hp (i : ℕ) : 8192 ≤ advance x i := by
    by_contra! hm
    exact hn i (eight_k (stays_positive hl _) hm)
  refine ⟨⟨ho,hl,hu,fun i => le_trans (by decide) (hp i)⟩,?_⟩
  intro t ht hb
  obtain ⟨_,_,_,hg,hs,_⟩ := ht
  have he := hs 1 1 (by decide) le_rfl
  have hi : advance x t % 2 = 1 := by
    change 27 * 1 < 43 * (0 + advance x t % 2) at he
    omega
  rw [show (636 : ℕ) + 4 = 640 by decide] at hb
  refine ⟨hp t,mem_filter.mpr ⟨mem_Ico.mpr ⟨hp t,hb⟩,hi,hg,hs L,?_⟩⟩
  cases eq : lands D (advance x t) with
  | false => rfl
  | true => exact False.elim (hn _ (lands_sound _ _ eq))

theorem cost_640 : charge 636 ≤ 1.21276 := by
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left stock_640 (by norm_num : (0 : ℝ) ≤ 0.494))
    (fee_nonneg 640)
  unfold charge
  exact hh.trans (by norm_num [fee])

theorem finite_weight :
    ∃ p : ℝ, Tendsto (average Settles) atTop (𝓝 p) ∧
      ∀ L D : ℕ, 0.999071 - 47342000 * harm (unresolved L D) < p := by
  obtain ⟨q,ht⟩ := stable_density stable_settles.neg
  refine ⟨1 - q,complement_limit ht,fun L D => ?_⟩
  have hh := ledger_total stable_settles.neg ht (counterexample_budget L D)
  have hi := harm_nonneg (unresolved L D)
  have hq : 0 ≤ q := ge_of_tendsto ht (Eventually.of_forall fun n => (average_mem _ n).1)
  have h' := mul_le_mul_of_nonneg_right kappa_strict.le hq
  have eq : fee 13 = 204289723200 := by norm_num [fee]
  rw [eq] at hh
  linarith only [hh,hi,h',cost_640]

end CollatzLocal.Descent.Record
end
