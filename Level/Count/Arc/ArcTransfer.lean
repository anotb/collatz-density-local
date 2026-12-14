module

public import Level.Count.Arc.ArcBase

/-!
# From finite complex arrays to uniform bounds on a time arc

The approximate rows and their defects do not use the time frequency.
In particular one array suffices for an entire arc. At count zero the
same depth reappears, so the strict test is essential.
-/

@[expose] public section

namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five.Residual

noncomputable section

variable {s : ℕ} {z : ℂ}

def rowPair (z : ℂ) (x : ResidueGroup s) (a : ℕ → ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ j ∈ range (t+1), a t j * future z x t j

theorem pair_push (hz : ‖z‖ = 1) (x : ResidueGroup s) (a : ℕ → ℕ → ℂ) (t : ℕ) :
    (∑ j ∈ range (t+2), push x a t j * future z x (t+1) j) = rowPair z x a t := by
  let p := future z x (t+1)
  have h₀ : (∑ j ∈ range (t+2), (if j ≤ t then a t j / 2 else 0) * p j) =
      ∑ j ∈ range (t+1), a t j / 2 * p j := by
    rw [sum_range_succ, ite_eq_right (by omega : ¬t+1 ≤ t), zero_mul, add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (mem_range_succ_iff.mp hj)]
  have h₁ : (∑ j ∈ range (t+2),
      (if j = 0 then 0 else a t (j-1) * turn x t (j-1) / 2) * p j) =
      ∑ j ∈ range (t+1), a t j * turn x t j / 2 * p (j+1) := by
    rw [sum_range_succ']
    simp
  simp only [push, add_mul, sum_add_distrib]
  rw [h₀, h₁, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  dsimp [p]
  linear_combination -a t j / 2 * future_step hz x t j

theorem clock_identity (hz : ‖z‖ = 1) (x : ResidueGroup s)
    (a : ℕ → ℕ → ℂ) (ha : a 0 0 = 1) (n : ℕ) :
    clock z s x = rowPair z x a n +
       ∑ t ∈ range n, ∑ j ∈ range (t+2), residual x a t j * future z x (t+1) j := by
  induction n with
  | zero => simp [rowPair, ha, future_first]
  | succ n ih =>
    rw [ih, sum_range_succ]
    have ht : (∑ j ∈ range (n+2), residual x a n j * future z x (n+1) j) =
        rowPair z x a n - rowPair z x a (n+1) := by
      simp only [Five.Residual.residual, sub_mul, sum_sub_distrib, pair_push hz]
      rfl
    rw [ht]
    ring

/-- Use `C` for unfinished rows, and `B` as the upper bound on `‖2/z - 1‖`. -/
def arcPrice (C : ℕ → ℝ) (B : ℝ) (s j : ℕ) : ℝ :=
  if j < s then C (s-j) else B ^ (j-s)

def arcCost (x : ResidueGroup s) (a : ℕ → ℕ → ℂ) (n : ℕ) (W : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (n+1), ‖a n j‖ * W j) +
    ∑ t ∈ range n, ∑ j ∈ range (t+2), ‖residual x a t j‖ * W j

theorem clock_estimate (hz : ‖z‖ = 1) {x : ResidueGroup s} (hx : IsUnit x)
    (C : ℕ → ℝ) {B : ℝ} (hb : ‖after z‖ ≤ B)
    (a : ℕ → ℕ → ℂ) (ha : a 0 0 = 1) (n : ℕ)
    {M : ℝ} (hm : 1 ≤ M)
    (hc : ∀ d ≤ s, ∀ y : ResidueGroup d, IsUnit y → ‖clock z d y‖ ≤ C d * M) :
    ‖clock z s x‖ ≤ arcCost x a n (arcPrice C B s) * M := by
  have hle (v : ℂ) (t j : ℕ) :
      ‖v * future z x t j‖ ≤ (‖v‖ * arcPrice C B s j) * M := by
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg v)
    rcases lt_or_ge j s with hj | hj
    · rw [future_before z x _ _ hj.le, norm_mul, norm_pow, hz, one_pow, one_mul,
        arcPrice, ite_eq_left hj]
      exact hc _ (Nat.sub_le s j) _ ((Five.Marked.unit_shift hx t).map _)
    rw [future_after z x _ _ hj, norm_mul, norm_pow, hz, one_pow, one_mul,
      norm_pow, arcPrice, ite_eq_right (not_lt.mpr hj)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hb _).trans
      (le_mul_of_one_le_right (pow_nonneg ((norm_nonneg _).trans hb) _) hm)
  rw [clock_identity hz x a ha n, arcCost, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold rowPair
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun j _ => hle (a n j) n j
  · refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun t _ => (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun j _ => hle (residual x a t j) (t+1) j

/-- A certificate may use distinct lengths and arrays at distinct frequencies. -/
def ArcTest (C : ℕ → ℝ) (B : ℝ) (x : ResidueGroup s) : Prop :=
  ∃ (n : ℕ) (a : ℕ → ℕ → ℂ), a 0 0 = 1 ∧ arcCost x a n (arcPrice C B s) < C s

theorem clock_certified (hz : ‖z‖ = 1) (K : ℕ) (C B : ℕ → ℝ)
    (hp : ∀ d ≤ K, 0 < C d)
    (hb : ∀ d ≤ K, ‖after z‖ ≤ B d)
    (tests : ∀ d ≤ K, ∀ x : ResidueGroup d, IsUnit x →
      ‖clock z d x‖ ≤ C d ∨ ArcTest C (B d) x)
    (hs : s ≤ K) (x : ResidueGroup s) (hx : IsUnit x) :
    ‖clock z s x‖ ≤ C s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    let f (u : (ResidueGroup s)ˣ) := ‖clock z s (u : ResidueGroup s)‖
    obtain ⟨w, -, hw⟩ := exists_max_image univ f univ_nonempty
    have bound (y : ResidueGroup s) (hy : IsUnit y) : ‖clock z s y‖ ≤ f w := by
      obtain ⟨v, rfl⟩ := hy
      exact hw v (mem_univ _)
    apply (bound x hx).trans
    by_contra! bad
    have hpos := hp s hs
    have hm : 1 ≤ f w / C s := (one_le_div hpos).2 bad.le
    have he : C s * (f w / C s) = f w := by field_simp
    have hc : ∀ d ≤ s, ∀ y : ResidueGroup d, IsUnit y →
        ‖clock z d y‖ ≤ C d * (f w / C s) := by
      intro d hd y hy
      rcases hd.eq_or_lt with rfl | hlt
      · exact (bound y hy).trans_eq he.symm
      · exact (ih d hlt (hd.trans hs) y hy).trans
          (le_mul_of_one_le_right (hp d (hd.trans hs)).le hm)
    rcases tests s hs w w.isUnit with ok | ⟨n, a, ha, hcst⟩
    · exact (not_lt_of_ge ok) bad
    have hle : f w ≤ arcCost (w : ResidueGroup s) a n (arcPrice C (B s) s) * (f w / C s) :=
      clock_estimate hz w.isUnit C (hb s hs) a ha n hm hc
    exact (not_lt_of_ge hle)
      ((mul_lt_mul_of_pos_right hcst (lt_of_lt_of_le zero_lt_one hm)).trans_eq he)

end
end CollatzLocal.Narrow
end
