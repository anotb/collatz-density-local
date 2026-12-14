module

public import Level.Count.Arc.ArcPrice
import Level.Dyadic.Center

/-!
# A single family of finite tests for the shorter arc

Use the exact normalized price even on counts that have already reached
the target depth. This removes the comparison with the unmarked price on
these counts. Small depths and small odd numerators may use the same
test as all other frequencies.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five.Residual
open scoped ComplexConjugate
noncomputable section

variable {s : ℕ}

theorem turn_neg (x : ResidueGroup s) (t j : ℕ) :
    turn (-x) t j = conj (turn x t j) := by
  rw [turn, turn, neg_mul, mul_neg, ← AddChar.map_neg_eq_conj]

theorem residual_neg (x : ResidueGroup s) (a : ℕ → ℕ → ℂ) (t j : ℕ) :
    residual (-x) (fun i k => conj (a i k)) t j = conj (residual x a t j) := by
  unfold Five.Residual.residual push
  split_ifs <;> simp [turn_neg, map_ofNat]

theorem ArcTest.neg {C : ℕ → ℝ} {B : ℝ} {x : ResidueGroup s}
    (h : ArcTest C B x) : ArcTest C B (-x) := by
  obtain ⟨n, a, ha, he⟩ := h
  refine ⟨n, (fun i k => conj (a i k)), by simp [ha], ?_⟩
  simpa only [arcCost, residual_neg, Complex.norm_conj] using he

def shortCharge (s j : ℕ) : ℝ :=
  arcPrice shortBound 1.00256 s j / shortBound s

theorem shortCharge_pos (s j : ℕ) : 0 < shortCharge s j := by
  refine div_pos ?_ (shortBound_pos _)
  rw [arcPrice]
  split
  · exact shortBound_pos _
  · positivity

/-- The only inputs are finite rows. No test depends on the time angle. -/
def ShortRows : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 176 → ∀ u : ℕ, u ≤ 277 → ∀ a : ℤ, 0 < a → Odd a →
    2 ^ (u+1) * a ≤ (3 : ℤ)^d → IsUnit (a : ResidueGroup d) →
      ∃ (n : ℕ) (A : ℕ → ℕ → ℂ), A 0 0 = 1 ∧
        arcCost (2 ^ u * (a : ResidueGroup d)) A n (shortCharge d) < 1

theorem short_rows_test (h : ShortRows) (hs : 0 < s) (ht : s ≤ 176)
    (x : ResidueGroup s) (hx : IsUnit x) : ArcTest shortBound 1.00256 x := by
  obtain ⟨u, a, ha, hb, _, hu, rfl⟩ := Binary.center hs x hx
  have hp : 0 < |a| := abs_pos.mpr (by rintro rfl; simp at ha)
  have hl : u ≤ 277 := by
    have hc : (2 : ℤ) ^ (u+1) ≤ 3 ^ 176 :=
      (le_mul_of_one_le_right (by positivity) (by omega : 1 ≤ |a|)).trans
        (hb.trans (pow_le_pow_right₀ (by norm_num) ht))
    by_contra! hbad
    have hge : (2 : ℤ)^279 ≤ 3^176 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 279 ≤ u+1)).trans hc
    rw [show 279 = 9 * 31 by decide, pow_mul] at hge
    norm_num at hge
  have pos (b : ℤ) (hb' : 0 < b) (ho : Odd b) (hsize : 2 ^ (u+1) * b ≤ (3 : ℤ)^s)
      (hunit : IsUnit (b : ResidueGroup s)) : ArcTest shortBound 1.00256
        (2 ^ u * (b : ResidueGroup s)) := by
    obtain ⟨n, A, hA, hcost⟩ := h s hs ht u hl b hb' ho hsize hunit
    refine arcTest_of_cost hA (shortBound_pos _) ?_ hcost
    intro j _
    rw [shortCharge, div_mul_cancel₀ _ (shortBound_pos _).ne']
  rcases lt_or_ge a 0 with hneg | hnonneg
  · rw [abs_of_neg hneg] at hb
    have h' := (pos (-a) (by omega) ha.neg hb (by rw [Int.cast_neg]; exact hu.neg)).neg
    simpa only [Int.cast_neg, mul_neg, neg_neg] using h'
  rw [abs_of_nonneg hnonneg] at hp hb
  exact pos a hp ha hb hu

theorem short_clock (h : ShortRows) {z : ℂ} (hz : ‖z‖ = 1)
    (hb : ‖after z‖ ≤ 1.00256) (x : ResidueGroup s) (hx : IsUnit x) :
    ‖clock z s x‖ ≤ shortBound s := by
  have hsmall (d : ℕ) (hd : d ≤ 176) (y : ResidueGroup d) (hy : IsUnit y) :
      ‖clock z d y‖ ≤ shortBound d := by
    refine clock_certified hz 176 shortBound (fun _ => 1.00256)
      (fun k _ => shortBound_pos k) (fun _ _ => hb) ?_ hd y hy
    intro k hk w hw
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · left
      exact (clock_unit hz 0 w).trans (by norm_num [shortBound, localWeight, localSeed])
    exact Or.inr (short_rows_test h hpos hk w hw)
  rcases le_total s 176 with hs | hs
  · exact hsmall s hs x hx
  have he : shortBound s = shortBound 176 := by
    rw [shortBound, shortBound, min_eq_left (by omega : 180 ≤ s+4)]
    rfl
  rw [he]
  exact clock_mono hz (hsmall 176 le_rfl) hs x hx

/-- The shorter arc estimate, including the extension above depth 176. -/
theorem short_arc (h : ShortRows) {θ : ℝ} (hθ : |θ| ≤ 0.046)
    (x : ResidueGroup s) (hx : IsUnit x) :
    ‖Five.Marked.dft s x (fun n => Complex.exp (Complex.I * θ) ^ n)‖ ≤
      5.65 / localWeight (min 180 (s+4)) :=
  short_clock h (Complex.norm_exp_I_mul_ofReal θ)
    ((after_arc hθ).trans (by norm_num)) x hx

end
end CollatzLocal.Narrow
end
