module

public import Level.Count.Arc.ArcMain
public import Level.Count.Arc.ArcGrid
import Level.Dyadic.Center

/-!
# A sparse skip grid with stronger prices at the early depths

A gain of 1300 per thousand at depth 25 reduces the price of unfinished
counts in the long rows. It decreases to zero by depth 78, leaving the
requested bound unchanged there and above.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens
open scoped ComplexConjugate
noncomputable section

variable {s : ℕ} {C : ℕ → ℝ} {B δ : ℝ}

def gain (d : ℕ) : ℕ :=
  if d ≤ 25 then 1300 * d / 25 else 1300 * (78-d) / 53

def steepBound (d : ℕ) : ℝ :=
  shortBound d / (1 + gain d / (1000 : ℝ))

theorem steep_pos (d : ℕ) : 0 < steepBound d :=
  div_pos (shortBound_pos _) (by positivity)

theorem steep_le (d : ℕ) : steepBound d ≤ shortBound d :=
  div_le_self (shortBound_pos d).le (le_add_of_nonneg_right (by positivity))

theorem DiscountTest.neg {x : ResidueGroup s}
    (h : DiscountTest C B δ x) : DiscountTest C B δ (-x) := by
  obtain ⟨n, a, ha, he⟩ := h
  refine ⟨n, (fun i k => conj (a i k)), by simp [ha], ?_⟩
  simpa only [arcCost, residual_neg, Complex.norm_conj] using he

/-- Zero entries correspond to omitted skips. -/
def GridPrices (V : ℕ → ℝ) : Prop :=
  ∀ u ≤ 277, ∀ d : ℕ, 1 ≤ d → d ≤ 176 → (2 : ℤ)^(u+1) ≤ 3^d →
    ∃ v ≤ u, 0 < V v ∧ u-v < d ∧ gridPrice steepBound d (u-v) (V v) < steepBound d

def SparseRows (V : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 176 → ∀ v ≤ 277, 0 < V v → ∀ a : ℤ, 0 < a → Odd a →
    2 ^ (v+1) * a ≤ (3 : ℤ)^d → IsUnit (a : ResidueGroup d) →
      DiscountTest steepBound 1.0625 (V v) (2 ^ v * (a : ResidueGroup d))

theorem sparse_test {V : ℕ → ℝ} (hV : GridPrices V) (h : SparseRows V)
    (hs : 0 < s) (ht : s ≤ 176) (x : ResidueGroup s) (hx : IsUnit x) :
    GridTest steepBound 1.0625 x := by
  obtain ⟨u, a, ha, hb, _, hu, rfl⟩ := Binary.center hs x hx
  have hp : 0 < |a| := abs_pos.mpr (by rintro rfl; simp at ha)
  have hc : (2 : ℤ) ^ (u+1) ≤ 3^s :=
    (le_mul_of_one_le_right (by positivity) (by omega : 1 ≤ |a|)).trans hb
  have hl : u ≤ 277 := by
    by_contra! hbad
    have hge : (2 : ℤ)^279 ≤ 3^176 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 279 ≤ u+1)).trans
        (hc.trans (pow_le_pow_right₀ (by norm_num) ht))
    rw [show 279 = 9 * 31 by decide, pow_mul] at hge
    norm_num at hge
  obtain ⟨v, hv, hvp, hr, hprice⟩ := hV u hl s hs ht hc
  refine ⟨u-v, V v, hr, hprice, ?_⟩
  intro j hj hgood
  have hj' := hj.trans_lt hr
  have hc' : 2 ^ (v+1) * |a| ≤ (3 : ℤ) ^ (s-j) :=
    grid_center hj'.le (by rwa [Nat.add_sub_of_le hv]) hgood
  have he : (2 : ResidueGroup s)^u = 2^(v+(u-v)) :=
    by rw [Nat.add_sub_of_le hv]
  rw [he, grid_freq]
  have hy : IsUnit (a : ResidueGroup (s-j)) := by
    simpa only [map_intCast] using (hu.map (residueReduction (Nat.sub_le s j)))
  have hh := h (s-j) (by omega) (by omega) v (hv.trans hl) hvp
  rcases lt_or_ge a 0 with hneg | hnonneg
  · rw [abs_of_neg hneg] at hc'
    have h' := (hh (-a) (by omega) ha.neg hc' (by rw [Int.cast_neg]; exact hy.neg)).neg
    simpa only [Int.cast_neg, mul_neg, neg_neg] using h'
  rw [abs_of_nonneg hnonneg] at hp hc'
  exact hh a hp ha hc' hy

theorem sparse_clock {V : ℕ → ℝ} (hV : GridPrices V) (h : SparseRows V)
    {z : ℂ} (hz : ‖z‖ = 1) (hb : ‖after z‖ ≤ 1.0625)
    (x : ResidueGroup s) (hx : IsUnit x) :
    ‖clock z s x‖ ≤ steepBound s := by
  have hsmall (d : ℕ) (hd : d ≤ 176) (y : ResidueGroup d) (hy : IsUnit y) :
      ‖clock z d y‖ ≤ steepBound d := by
    refine grid_certified hz (fun k _ => steep_pos k) ?_ hb
      (fun _ => sparse_test hV h) hd y hy
    norm_num [steepBound, gain, shortBound, localWeight, localSeed]
  rcases le_total s 176 with hs | hs
  · exact hsmall s hs x hx
  have he : steepBound s = steepBound 176 := by
    have hg : gain s = 0 := by unfold gain; split_ifs <;> omega
    rw [steepBound, steepBound, shortBound, shortBound, min_eq_left (by omega : 180 ≤ s+4), hg]
    rfl
  rw [he]
  exact clock_mono hz (hsmall 176 le_rfl) hs x hx

theorem sparse_arc {V : ℕ → ℝ} (hV : GridPrices V) (h : SparseRows V)
    {θ : ℝ} (hθ : |θ| ≤ 0.25) (x : ResidueGroup s) (hx : IsUnit x) :
    ‖Five.Marked.dft s x (fun n => Complex.exp (Complex.I * θ) ^ n)‖ ≤
      5.65 / localWeight (min 180 (s+4)) :=
  (sparse_clock hV h (Complex.norm_exp_I_mul_ofReal θ)
    ((after_arc hθ).trans (by norm_num)) x hx).trans (steep_le _)

end
end CollatzLocal.Narrow
end
