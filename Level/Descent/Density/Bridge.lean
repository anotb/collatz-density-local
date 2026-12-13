module

public import Level.Descent.Density.Main

/-! A finite sufficient condition for a lower density of trajectories reaching 1. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset Topology Filter CollatzLocal.Slide

/-- A bounded ordinary Collatz test. -/
def lands : ℕ → ℕ → Bool
  | 0, x => x == 1
  | i+1, x => (x == 1) || lands i (collatz x)

theorem lands_sound (n x : ℕ) (h : lands n x = true) : Settles x := by
  induction n generalizing x with
  | zero =>
    simp only [lands,beq_iff_eq] at h
    exact ⟨0,h⟩
  | succ n ih =>
    simp only [lands,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h|h
    · exact ⟨0,h⟩
    · exact visit_prev (ih _ h)

theorem small_numbers : ∀ x < 128, 0 < x → lands 128 x = true := by
  decide +kernel

/-- Small starts still eligible to be an exceptional cut after two finite tests.
The parameters are a prefix length in shortcuts and a budget in ordinary steps. -/
def candidates (L D : ℕ) : Finset ℕ :=
  (Ico 128 (2 ^ 640)).filter fun x => Above 27 43 L x ∧ lands D x = false

theorem failed_budget (L D : ℕ) : BandCost (fun x => ¬Settles x)
    (9.146345 + 1097561400000 * harm (candidates L D)) := by
  intro S h
  apply finite_bridge
  intro x hx
  obtain ⟨ho,hl,hu,hf⟩ := h x hx
  have hn (i : ℕ) : ¬ Settles (advance x i) := fun h =>
    hf (visit_from (G := fun y => y = 1) i h)
  have hp (i : ℕ) : 128 ≤ advance x i := by
    by_contra! hm
    have he : 0 < advance x i := by
      by_contra! hz
      have hh := reach_lo x i
      rw [show advance x i = 0 by omega, mul_zero] at hh
      exact (not_lt_of_ge hh) (lt_of_lt_of_le (by positivity) hl)
    exact hn i (lands_sound _ _ (small_numbers _ hm he))
  refine ⟨ho,hl,hu,hp,fun i _ hi hs => ?_⟩
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hp i,hi⟩,hs L,?_⟩
  cases he : lands D (advance x i) with
  | false => rfl
  | true => exact False.elim (hn i (lands_sound D _ he))

theorem convergence_bound :
    ∃ p : ℝ, Tendsto (average Settles) atTop (𝓝 p) ∧
      ∀ L D : ℕ, 0.9971 - 255000000 * harm (candidates L D) < p := by
  obtain ⟨q,ht⟩ := stable_density stable_settles.neg
  refine ⟨1-q,complement_limit ht,fun L D => ?_⟩
  have hh := density_budget stable_settles.neg ht (failed_budget L D)
  have hi := harm_nonneg (candidates L D)
  have hq : 0 ≤ q := ge_of_tendsto ht (Eventually.of_forall fun n => (average_mem _ n).1)
  have h' := mul_le_mul_of_nonneg_right kappa_lower.le hq
  linarith only [hh,hi,h']

end CollatzLocal.Descent
end
