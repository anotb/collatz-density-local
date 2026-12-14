module

public import Level.Count.Selection.SelectDelay
public import Level.Count.Selection.SelectWindows
public import Level.Count.Selection.SelectApply
public import Level.Count.Forecast.Native
public import Level.Count.Power.PowerMixed
public import Level.Count.Arc.ArcFinite

/-!
# Residual rates for the native 600-trit family

For the first 41 bands use the smallest residual depth and the shortest
delay. In the final four bands test every delay through 80. For larger
delays both unmarked bounds decrease, so the first one suffices.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked

set_option maxRecDepth 6144
set_option exponentiation.threshold 2500
attribute [local irreducible] frameSuffixes countBits

def rateUnits (j i : ℕ) : ℕ := rateDigit j i * 2 ^ 68

noncomputable def rateValue (j i : ℕ) : ℝ := (rateUnits j i : ℝ) / 2 ^ 96

theorem rateValue_eq (j i : ℕ) : rateValue j i = (rateDigit j i : ℝ) / 2 ^ 28 := by
  rw [rateValue, rateUnits]
  push_cast
  ring

def earlyPrice (j i r : ℕ) : Prop :=
  arcMarked r + selectU r ≤ 2 * rateUnits j i ∨
    arcRoot j * selectSteep r + arcLate j * arcMarked r ≤ rateUnits j i * 2 ^ 96

instance (j i r : ℕ) : Decidable (earlyPrice j i r) := by unfold earlyPrice; infer_instance

def latePrice (j i k s : ℕ) : Prop :=
  selectU s + selectU k ≤ 2 * rateUnits j i ∨
    k ≤ 80 ∧ s ≤ 525 ∧
      selectU s * selectLow (s + 9) * 2 ^ 32 +
        selectU k * (delayLine (delayIndex k)).price s * 2 ^ 96 ≤
      2 * rateUnits j i * selectLow (s + 9) * 2 ^ 32

instance (j i k s : ℕ) : Decidable (latePrice j i k s) := by unfold latePrice; infer_instance

def firstDelay (j : ℕ) : ℕ := cut600 j + 42 - 2044

def lastTestDelay (j : ℕ) : ℕ := min (cut600 (j + 1) + 41 - 2044) (max 81 (firstDelay j))

private theorem cut_separation : ∀ j < 45,
    (j < 41 → cut600 (j + 1) + 41 ≤ 2044) ∧
    (41 ≤ j → 2044 ≤ cut600 j + 41) := by decide +kernel

set_option maxHeartbeats 3000000 in
-- The 8,196 rates on the early side of the last marked one.
private theorem early_checks : ∀ j < 41,
    ∀ u < (rateRow j).high + 1 - (rateRow j).low,
      earlyPrice j ((rateRow j).low + u) (cut600 j + 42 - ((rateRow j).low + u)) :=
  by decide +kernel

def LateChecks (j : ℕ) : Prop :=
  ∀ u < (rateRow j).high + 1 - (rateRow j).low,
    ∀ v < lastTestDelay j + 1 - firstDelay j,
      latePrice j ((rateRow j).low + u) (firstDelay j + v)
        (2044 - ((rateRow j).low + u) + (firstDelay j + v))

instance (j : ℕ) : Decidable (LateChecks j) := by unfold LateChecks; infer_instance

set_option maxHeartbeats 4000000 in
-- The 13,499 late tests include every nontrivial delay correction.
private theorem late_checks (j : ℕ) (hl : 41 ≤ j) (hu : j < 45) : LateChecks j := by
  interval_cases j <;> decide +kernel

variable {j i a k r s : ℕ}

theorem earlyPrice_for (hj : j < 41) (hi : NeedsRate j i) :
    earlyPrice j i (cut600 j + 42 - i) := by
  obtain ⟨hl, hh⟩ := hi
  have h := early_checks j hj (i - (rateRow j).low) (by omega)
  rwa [Nat.add_sub_of_le hl] at h

theorem latePrice_for (hj : j < 45) (hj' : 41 ≤ j) (hi : NeedsRate j i)
    (hl : firstDelay j ≤ k) (hu : k ≤ cut600 (j + 1) + 41 - 2044)
    (hk : k ≤ 800) (hs : 2044 - i + k ≤ 800) :
    latePrice j i k (2044 - i + k) := by
  obtain ⟨h₁,h₂⟩ := hi
  let b := min k (max 81 (firstDelay j))
  have hlo : firstDelay j ≤ b := by unfold b; omega
  have hhi : b ≤ lastTestDelay j := by unfold lastTestDelay b; omega
  have h := late_checks j hj' hj (i - (rateRow j).low) (by omega)
    (b - firstDelay j) (by omega)
  rw [Nat.add_sub_of_le h₁, Nat.add_sub_of_le hlo] at h
  rcases (min_le_left k (max 81 (firstDelay j))).eq_or_lt with he | he
  · change b = k at he
    rwa [he] at h
  change b < k at he
  have ht : 80 < b := by unfold b at *; omega
  have h' : selectU (2044 - i + b) + selectU b ≤ 2 * rateUnits j i := by
    rcases h with h | h
    · exact h
    · exact (not_le.mpr ht h.1).elim
  left
  exact (Nat.add_le_add (selectU_anti (Nat.add_le_add_left he.le (2044 - i)) hs)
    (selectU_anti he.le hk)).trans h'

private theorem half_price {M U Z : ℕ} (h : M + U ≤ 2 * Z) :
    ((M : ℝ) / 2 ^ 96 + (U : ℝ) / 2 ^ 96) / 2 ≤ (Z : ℝ) / 2 ^ 96 := by
  have he : (M : ℝ) + U ≤ 2 * (Z : ℝ) := by exact_mod_cast h
  linarith only [he]

private theorem arc_price {R L V M Z : ℕ} (h : R * V + L * M ≤ Z * 2 ^ 96) :
    (R : ℝ) / 2 ^ 96 * ((V : ℝ) / 2 ^ 96) + (L : ℝ) / 2 ^ 96 * ((M : ℝ) / 2 ^ 96) ≤
      (Z : ℝ) / 2 ^ 96 := by
  have he : (R : ℝ) * V + (L : ℝ) * M ≤ (Z : ℝ) * 2 ^ 96 := by exact_mod_cast h
  field_simp
  linarith only [he]

private theorem delay_price {X B D P Z : ℕ} (hp : 0 < P)
    (h : X * P * 2 ^ 32 + B * D * 2 ^ 96 ≤ 2 * Z * P * 2 ^ 32) :
    ((X : ℝ) / 2 ^ 96 + (B : ℝ) / 2 ^ 96 * ((D : ℝ) / 2 ^ 32) / ((P : ℝ) / 2 ^ 96)) / 2 ≤
      (Z : ℝ) / 2 ^ 96 := by
  have he : (X : ℝ) * P * 2 ^ 32 + (B : ℝ) * D * 2 ^ 96 ≤ 2 * (Z : ℝ) * P * 2 ^ 32 := by
    exact_mod_cast h
  field_simp
  linarith only [he]

theorem earlyPrice.bound (h : earlyPrice j i r) (hu : PrimitiveProfile)
    (hc : ArcCover) (hj : j < 45) (hr : r ≤ 800) (hrs : r ≤ s)
    {d : ℕ} (hd : arcLength j ≤ d) (x : ResidueGroup s) (hx : IsUnit x) (m : ℕ) :
    ‖dft s x (fun t => (waitAvg d (arcWindow m) t : ℂ))‖ ≤ rateValue j i := by
  refine (hc.band_price hj hd hrs (arcMarked_bound hr) (selectU_bound hu hr) x hx m).trans ?_
  rcases h with h | h
  · exact min_le_of_left_le (half_price h)
  exact min_le_of_right_le (le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (selectSteep_ge hr) (by positivity)) le_rfl) (arc_price h))

theorem latePrice.bound (h : latePrice j i k s) (hu : PrimitiveProfile) (rows : DelayRows 525)
    (hk : k < s) (hs : s ≤ 800) (x : ResidueGroup s) (hx : IsUnit x) (m : ℕ) :
    ‖delayValue hk.le x (fun t => (arcWindow m t : ℂ))‖ ≤ rateValue j i := by
  have hx' := selectU_bound hu hs x hx
  have hk' := hk.le.trans hs
  rcases h with h | ⟨ht,hs',h⟩
  · exact (delay_half hk.le hx hx' (selectU_bound hu hk') (selectU_pos hk')
      (selectWindow_test m)).trans (half_price h)
  have hh := (chosenDelay_ledger ht).half rows hk hs' hx hx'
      (selectU_bound hu hk') (selectU_pos hk') (selectWindow_test m)
  have hp := selectLow_pos (by omega : s + 9 ≤ 800)
  have hv : (selectLow (s + 9) : ℝ) / 2 ^ 96 ≤ delayWeight s :=
    selectLow_le (by omega : s + 9 ≤ 800)
  have hn : 0 ≤ chosenDelay k s := by unfold chosenDelay DelayLine.cost; positivity
  refine hh.trans (le_trans ?_ (delay_price hp h))
  exact div_le_div_of_nonneg_right (add_le_add le_rfl ((min_le_right _ _).trans
    (div_le_div_of_nonneg_left (mul_nonneg (selectU_pos hk').le hn) (by positivity) hv)))
    (by norm_num)

theorem residualRates_of_arcs (hu : PrimitiveProfile) (hc : ArcCover) (rows : DelayRows 525) :
    ResidualRates600 := by
  intro j hj i hi hfail a ha hb
  obtain ⟨hi', hlim⟩ := rateLimit_reduction hj hi hfail
  rw [← rateValue_eq] at hlim
  obtain ⟨hpos,_,hmax⟩ := hi'.depth hj ha hb
  have hh := (selectBit_before j hj).2.1
  have hia : i ≤ 2043 := (mem_Icc.mp hi).2.trans (min_le_left _ _)
  have haq : a + 41 ≤ 2400 := by
    have := (selectBit_before j hj).2.2.2.2.1
    omega
  have hred : a + 41 - i ≤ 2400 - i := by omega
  refine ⟨hpos, ?_⟩
  intro x hx
  have hy := hx.map (residueReduction hred)
  refine le_trans ?_ hlim
  rcases lt_or_ge j 41 with he | he
  · have he' := (cut_separation j hj).1 he
    rw [frameClock_early hh hpos (by omega)]
    exact (earlyPrice_for he hi').bound hu hc hj (by omega) (by omega)
      (by unfold arcLength; omega) _ hy _
  have he' := (cut_separation j hj).2 he
  have ht := latePrice_for (k := a + 41 - 2044) hj he hi' (by unfold firstDelay; omega)
    (by omega) (by omega) (by omega)
  rw [show 2044 - i + (a + 41 - 2044) = a + 41 - i by omega] at ht
  rw [frameClock_late hh hia (by omega) haq]
  exact ht.bound hu rows (by omega) (by omega) _ hy _

theorem select600_of_profiles {Good : ℕ → Prop} (hu : PrimitiveProfile) (hc : ArcCover)
    (rows : DelayRows 525) (hgood : ForecastGoal Good) :
    ∃ C F : Finset ℕ, 138 * 3 ^ 559 ≤ 10000 * C.card ∧
      (∀ y ∈ C, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) ∧
      (∀ y ∈ C, 512 * #{v ∈ range (3 ^ 1800) | y + 3 ^ 600 * v ∉ F} ≤ 3 ^ 1800) ∧
      (∀ t ∈ F, t < 3 ^ 2400 ∧ Good t) :=
  select600_apply native_entrance (residualRates_of_arcs hu hc rows) hgood

theorem select600_of_integer_covers {Good : ℕ → Prop} (hp : MixedProfile)
    (h₀ : ArcInteger.LowCover 3) (h₁ : ArcInteger.HighCover)
    (h₂ : ArcInteger.PacketCover 525) (hgood : ForecastGoal Good) :
    ∃ C F : Finset ℕ, 138 * 3 ^ 559 ≤ 10000 * C.card ∧
      (∀ y ∈ C, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) ∧
      (∀ y ∈ C, 512 * #{v ∈ range (3 ^ 1800) | y + 3 ^ 600 * v ∉ F} ≤ 3 ^ 1800) ∧
      (∀ t ∈ F, t < 3 ^ 2400 ∧ Good t) :=
  select600_of_profiles hp.primitive (ArcInteger.finite_cover h₀ h₁) h₂.rows hgood

end CollatzLocal.Narrow
end
