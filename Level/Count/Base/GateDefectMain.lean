module

public import Level.Count.Base.GateDefectRow

/-!
# A finite certificate for a primitive Fourier bound

Take the modulus after grouping the approximate amplitudes by count.
Use the same weight for each local error in that count, including errors
made before the final cut. A strict inequality absorbs the zero count.
-/

@[expose] public section

namespace CollatzLocal.Five.Residual
open Finset CollatzPosDens
noncomputable section

variable {s : ℕ}

def cost (x : ResidueGroup s) (a : ℕ → ℕ → ℂ) (n : ℕ) (P : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (n+1), ‖a n j‖ * (P s / P (s-j))) +
    ∑ t ∈ range n, ∑ j ∈ range (t+2), ‖residual x a t j‖ * (P s / P (s-j))

theorem estimate {x : ResidueGroup s} (hx : IsUnit x)
    (P : ℕ → ℝ) (hp : ∀ d, 0 < P d) (h0 : P 0 = 1)
    (a : ℕ → ℕ → ℂ) (ha : a 0 0 = 1) (n : ℕ)
    {M : ℝ} (hm : 1 ≤ M)
    (hc : ∀ d ≤ s, ∀ y : ResidueGroup d, IsUnit y → P d * ‖refLawDft d y‖ ≤ M) :
    P s * ‖refLawDft s x‖ ≤ cost x a n P * M := by
  have h : ∀ d ≤ s, ∀ y : ResidueGroup d, IsUnit y → ‖refLawDft d y‖ ≤ M / P d := by
    intro d hd y hy
    rw [le_div_iff₀ (hp d), mul_comm]
    exact hc d hd y hy
  have hle (v : ℂ) (t j : ℕ) :
      P s * ‖v * rest x t j‖ ≤ (‖v‖ * (P s / P (s-j))) * M := by
    rw [norm_mul]
    have hr := price hx (fun d => M / P d) (by simpa [h0] using hm) h t j
    calc
      _ ≤ P s * (‖v‖ * (M / P (s-j))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) (hp _).le
      _ = _ := by ring
  rw [identity x a ha n, cost, add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hp s).le).trans ?_
  rw [mul_add, pair]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hp s).le).trans ?_
    rw [mul_sum, sum_mul]
    exact sum_le_sum fun j _ => hle (a n j) n j
  · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hp s).le).trans ?_
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun t _ => ?_
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hp s).le).trans ?_
    rw [mul_sum, sum_mul]
    exact sum_le_sum fun j _ => hle (residual x a t j) (t+1) j

/-- Each unit can be handled directly, or by its own finite array.
The array need not be an exact orbit of the transfer. -/
theorem certified (K : ℕ) (P : ℕ → ℝ) (hp : ∀ d, 0 < P d) (h0 : P 0 = 1)
    (proofs : ∀ d ≤ K, ∀ x : ResidueGroup d, IsUnit x →
      P d * ‖refLawDft d x‖ ≤ 1 ∨
      ∃ (n : ℕ) (a : ℕ → ℕ → ℂ), a 0 0 = 1 ∧ cost x a n P < 1)
    (hs : s ≤ K) (x : ResidueGroup s) (hx : IsUnit x) :
    P s * ‖refLawDft s x‖ ≤ 1 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    let f (u : (ResidueGroup s)ˣ) := P s * ‖refLawDft s (u : ResidueGroup s)‖
    obtain ⟨w, -, hw⟩ := exists_max_image univ f univ_nonempty
    have bound (y : ResidueGroup s) (hy : IsUnit y) : P s * ‖refLawDft s y‖ ≤ f w := by
      obtain ⟨v, rfl⟩ := hy
      exact hw v (mem_univ _)
    apply (bound x hx).trans
    by_contra! bad
    have hc : ∀ d ≤ s, ∀ y : ResidueGroup d, IsUnit y → P d * ‖refLawDft d y‖ ≤ f w := by
      intro d hd y hy
      rcases hd.eq_or_lt with rfl | hlt
      · exact bound y hy
      · exact (ih d hlt (le_trans hd hs) y hy).trans bad.le
    rcases proofs s hs w w.isUnit with ok | ⟨n, a, ha, hcost⟩
    · exact (not_lt_of_ge ok) bad
    have he : f w ≤ cost (w : ResidueGroup s) a n P * f w :=
      estimate w.isUnit P hp h0 a ha n bad.le hc
    exact (not_lt_of_ge he) (mul_lt_of_lt_one_left (by linarith) hcost)

end

end CollatzLocal.Five.Residual
end
