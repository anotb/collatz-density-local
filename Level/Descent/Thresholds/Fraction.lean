module

public import Level.Descent.Thresholds.Ledger
public import Level.Descent.Thresholds.Capture
public import Level.Descent.Density.Main

/-! Pass from the harmonic estimate to ordinary Collatz visits on any fixed progression. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

open Topology Filter

def Enters (b x : ℕ) := Visits (fun y => 0 < y ∧ y < 2 ^ b) x

theorem kappa_strict : 0.14384 < kappa := by
  unfold kappa
  linarith only [Real.log_two_gt_d9,Real.log_three_lt_d9]

private theorem above_power {a b n : ℕ} (h : a ≤ b) (hb : 2 ^ b ≤ n) : ¬ n < 2 ^ a :=
  ((Nat.pow_le_pow_right (by decide) h).trans hb).not_gt

theorem stable_enters {b : ℕ} (hb : b ≤ 640) : Stable (Enters b) := by
  apply stable_visit
  intro y hy ho
  exact above_power hb hy ho.2

theorem stays_positive {x : ℕ} (hx : 2 ^ 218000 ≤ x) (i : ℕ) : 0 < advance x i := by
  by_contra! hz
  have hh := reach_lo x i
  rw [show advance x i = 0 by omega,mul_zero] at hh
  exact (not_lt_of_ge hh) (lt_of_lt_of_le (by positivity) hx)

theorem high_budget {n : ℕ} (hn : 9 ≤ n) :
    BandCost (fun x => ¬Enters (n + 4) x) (0.011 + charge n) := by
  intro S h
  apply above_only hn
  intro x hx
  obtain ⟨ho,hl,hu,hf⟩ := h x hx
  have h' (i) : 2 ^ (n + 4) ≤ advance x i := by
    by_contra! hm
    exact hf (visit_from (G := fun y => 0 < y ∧ y < 2 ^ (n + 4)) i
      ⟨0,stays_positive hl _,hm⟩)
  exact ⟨⟨ho,hl,hu,fun i => (show 128 ≤ 2 ^ (n + 4) from
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 7 ≤ n + 4 by omega)).trans (h' i)⟩,h'⟩

open Classical in
def Fraction (b : ℕ) (v : ℝ) : Prop :=
  ∃ p : ℝ, v < p ∧ ∀ u r : ℕ, r < u →
    Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ,
      0 < collatz^[t] (u * i + r) ∧ collatz^[t] (u * i + r) < 2 ^ b}) : ℝ) / N)
      atTop (𝓝 p)

theorem fraction {n : ℕ} {v : ℝ} (hn : 9 ≤ n) (hu : n + 4 ≤ 640) (hv : v ≤ 1)
    (price : 2.793 + charge n < 4315.2 * (1 - v)) :
    Fraction (n + 4) v := by
  have hf := stable_enters hu
  obtain ⟨q,ht⟩ := stable_density hf.neg
  refine ⟨1 - q,?_,lanes hf (complement_limit ht)⟩
  have hh := ledger_total hf.neg ht (high_budget hn)
  by_contra! hc
  have hq : 0 ≤ q := by linarith only [hc,hv]
  linarith only [hc,hh,price,mul_le_mul_of_nonneg_right kappa_strict.le hq]

end CollatzLocal.Descent.Record
end
