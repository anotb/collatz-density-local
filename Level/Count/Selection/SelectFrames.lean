module

public import Level.Count.Forecast.NativeDefs
public import Level.Count.Selection.SelectRestrict
public import Level.Five.FiltersLowWord
public import CollatzPosDens.Transfer.RefDensityMean

/-!
# The nested forecasts at the binary cuts

One scalar normalises the prepared family with its clock restriction
and before any enlarged upper-offset tests. Every later test just
removes words. All the removed words lie in a single exceptional set.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 2500
set_option maxRecDepth 4096

variable {P : Finset BWord} {θ : ℝ} {w : BWord}

-- Keep the finite search through 4,223 bits symbolic.
attribute [local irreducible] nativeInitial

noncomputable def nativeScale : ℝ := 3 * 2 ^ 65 * 3 ^ 41

noncomputable def frameWeight (P : Finset BWord) : ℝ :=
  8.2 / (nativeScale * bmass (nativeInitial P))

theorem frameWeight_bounds (hm : 8.2 ≤ nativeScale * bmass (nativeInitial P)) :
    0 ≤ frameWeight P ∧ frameWeight P ≤ 1 ∧
      frameWeight P * (nativeScale * bmass (nativeInitial P)) = 8.2 := by
  have hp := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8.2) hm
  unfold frameWeight
  exact ⟨by positivity, (div_le_one hp).mpr hm, div_mul_cancel₀ _ hp.ne'⟩

noncomputable def frameWords (P : Finset BWord) (H : ℕ) : Finset BWord :=
  (nativeInitial P).filter fun v =>
    (boff (v.take H) : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79

noncomputable def frameLaw (P : Finset BWord) (θ : ℝ) (H : ℕ) : ResidueGroup 2359 → ℝ :=
  restrictNative (fun x => ∑ u ∈ frameWords P H, 3 * 2 ^ 65 * θ *
    bT 2400 356 u (refDensity 356) x)

theorem frameWords_subset (P : Finset BWord) (H : ℕ) :
    frameWords P H ⊆ nativeInitial P := filter_subset _ _

theorem mem_frameWords {H : ℕ} :
    w ∈ frameWords P H ↔ w ∈ nativeInitial P ∧
      (boff (w.take H) : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79 := by
  rw [frameWords, mem_filter]

attribute [local irreducible] frameWords

theorem native_take_le (v : BWord) (H : ℕ) : (boff (v.take H) : ℝ) ≤ (boff v : ℝ) := by
  have h : boff (v.take H) ≤ boff (v.take H ++ v.drop H) := by
    rw [boff_append]
    exact le_add_of_nonneg_right (mul_nonneg (bwt_pos _).le (boff_nonneg _))
  rw [List.take_append_drop] at h
  exact_mod_cast h

theorem frameWords_anti (P : Finset BWord) {H J : ℕ} (hj : H ≤ J) :
    frameWords P J ⊆ frameWords P H := by
  intro u hu
  have hh := native_take_le (u.take J) H
  rw [List.take_take, min_eq_left hj] at hh
  rw [mem_frameWords] at hu ⊢
  exact ⟨hu.1, hh.trans hu.2⟩

theorem frameLaw_anti (P : Finset BWord) (hθ : 0 ≤ θ) {H J : ℕ} (hj : H ≤ J)
    (x : ResidueGroup 2359) : frameLaw P θ J x ≤ frameLaw P θ H x := by
  unfold frameLaw restrictNative
  exact sum_le_sum_of_subset_of_nonneg (frameWords_anti P hj) fun u _ _ =>
    mul_nonneg (by positivity) (bT_nonneg (refDensity_nonneg 356) _)

theorem nativeInitial_residue (hp : NativePrep P) (hw : w ∈ nativeInitial P) :
    headResidue 41 w = ↑(23967703934892055739 : ℕ) := by
  rw [mem_nativeInitial] at hw
  obtain ⟨_, _, _, _, h⟩ := hw
  obtain ⟨_, h₁, _, _, _, h₂⟩ := hp _ h
  have hl : 41 ≤ ones (w.take 1028) := le_trans (by decide) h₁
  exact (congrArg (headResidue 41) (List.take_append_drop 1028 w)).symm.trans
    ((headResidue_append_low hl (w.drop 1028)).trans h₂)

theorem frameLaw_mean (hp : NativePrep P) (θ : ℝ) (H : ℕ) :
    residueAvg 2359 (frameLaw P θ H) = θ * (nativeScale * bmass (frameWords P H)) := by
  unfold frameLaw
  rw [avg_restrictNative, bmass, mul_sum, mul_sum]
  simp only [proj_sum, proj_const_mul]
  refine sum_congr rfl fun u hu => ?_
  have hw : u ∈ nativeInitial P := frameWords_subset P H hu
  have hd := ((mem_nativeInitial (P := P) (w := u)).mp hw).2.1
  have hk : 41 ≤ ones u := by rw [hd]; decide
  have hl : 356 + ones u ≤ 2400 := by rw [hd]
  rw [proj_bT_low hk hl, residueReduction_natCast, nativeInitial_residue (w := u) hp hw,
    ite_eq_left rfl, residueAvg_refDensity, nativeScale]
  ring

theorem frameLaw_ceiling (hp : NativePrep P)
    (hm : 8.2 ≤ nativeScale * bmass (nativeInitial P)) (H : ℕ) :
    residueAvg 2359 (frameLaw P (frameWeight P) H) ≤ 8.2 := by
  obtain ⟨hθ, _, he⟩ := frameWeight_bounds hm
  rw [frameLaw_mean hp]
  apply le_trans _ he.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (frameWords_subset P H) (fun _ _ _ => by positivity))
    (by unfold nativeScale; positivity)) hθ

theorem frameLaw_lower (hp : NativePrep P)
    (hm : 8.2 ≤ nativeScale * bmass (nativeInitial P))
    (hl : nativeScale * bmass (nativeInitial P \ frameWords P 4223) ≤ 0.0000000004)
    {H : ℕ} (hh : H ≤ 4223) :
    8.2 - 0.0000000004 ≤ residueAvg 2359 (frameLaw P (frameWeight P) H) := by
  obtain ⟨hθ, hθ', he⟩ := frameWeight_bounds hm
  refine le_trans ?_ (residueAvg_mono (frameLaw_anti P hθ hh))
  rw [frameLaw_mean hp]
  have hs : bmass (nativeInitial P \ frameWords P 4223) =
      bmass (nativeInitial P) - bmass (frameWords P 4223) :=
    sum_sdiff_eq_sub (frameWords_subset P 4223)
  have h := (mul_le_mul_of_nonneg_left hl hθ).trans
    (mul_le_mul_of_nonneg_right hθ' (by norm_num))
  rw [hs, mul_sub, mul_sub, he] at h
  linarith only [h]

theorem frameWords_final (hp : NativePrep P) (hw : w ∈ frameWords P 4223) :
    ones w = 2044 ∧ w.getLast? = some true ∧ 4088 ≤ w.length ∧ w.length ≤ 4223 ∧
      59 / 64 ≤ (boff w : ℝ) ∧ (boff w : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79 := by
  rw [mem_frameWords, mem_nativeInitial] at hw
  obtain ⟨⟨hl, hd, he, ht, hP⟩, ha⟩ := hw
  obtain ⟨_, _, _, hlow, _, _⟩ := hp _ hP
  rw [List.take_of_length_le hl] at ha
  exact ⟨hd, he, ht, hl, hlow.le.trans (native_take_le _ _), ha⟩

end CollatzLocal.Narrow
end
