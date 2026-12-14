module

public import Level.Count.Forecast.BudgetCompare

/-!
# Backwards induction through the preliminary blocks

The bounds hold for every real trajectory satisfying the phase inequalities.
At each stage the proposed increment is checked by a natural-number comparison.
-/

@[expose] public section
namespace CollatzLocal.Narrow

/-- A lower bound for the deficit remaining above x after i preliminary blocks. -/
def Lower (n b p T x i v : ℕ) : Prop :=
  ∀ δ h, Trajectory n b p T x δ h → (v : ℝ) ≤ δ - x - h i

variable {n b p T x i v w D s t : ℕ}

private theorem core {q a δ r : ℝ}
    (hD : 183 ≤ D) (hs : 0 < s)
    (hq : q ≤ δ - r) {m : ℕ} (he : PhaseIncrements x m D s t q a) :
    50 * (phaseNum D t : ℝ) * (x - a) ≤
      50 * ((phaseDen D s t : ℝ) - phaseNum D t) * (δ - x - r) +
        (phaseDen D s t : ℝ) * 65536 := by
  have hle : (phaseNum D t : ℝ) ≤ phaseDen D s t := by exact_mod_cast (phaseNum_lt hD hs t).le
  have h := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hle)
  linarith only [h, he.total hD hs]

/-- The last option consumes all preliminary long blocks and has no short block. -/
theorem lower_last (hg : CubeGain (D - 91) 8 s t)
    (hc : OptionOK n b p T p D s t ∧
      50 * (phaseDen D s t - phaseNum D t) * v + phaseDen D s t * 65536 +
        50 * phaseNum D t * (155 * 65536) ≤ 50 * phaseNum D t * x) :
    Lower n b p T x p v := by
  intro δ h ha
  obtain ⟨q, a, hq, hlast, _, he⟩ := ha.2 p D s t hc.1 hg
  obtain ⟨_, hD, _, hs, _⟩ := hc.1
  have hlt := phaseNum_lt hD hs t
  have hlt' : (phaseNum D t : ℝ) < phaseDen D s t := by exact_mod_cast hlt
  have hcheck := (Nat.cast_le (α := ℝ)).mpr hc.2
  push_cast [Nat.cast_sub hlt.le] at hcheck
  have hlam := mul_le_mul_of_nonneg_left (hlast rfl) (Nat.cast_nonneg (α := ℝ) (phaseNum D t))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt')
  linarith only [core hD hs hq he, hlam, hcheck]

/-- Switch to the short block and debit its noise using the next long option. -/
theorem lower_switch (hg : CubeGain (D - 91) 8 s t)
    (hn : Lower n b p T x (i + 1) w)
    (hc : i < p ∧ OptionOK n b p T i D s t ∧
      50 * (143 * (phaseDen D s t - phaseNum D t) + 1790 * phaseNum D t) * v +
        143 * phaseDen D s t * 65536 ≤
      143 * 50 * phaseNum D t * x + 50 * 1790 * phaseNum D t * w) :
    Lower n b p T x i v := by
  intro δ h ha
  obtain ⟨q, a, hq, _, hshort, he⟩ := ha.2 i D s t hc.2.1 hg
  obtain ⟨_, hD, _, hs, _⟩ := hc.2.1
  have hlt := phaseNum_lt hD hs t
  have hlt' : (phaseNum D t : ℝ) < phaseDen D s t := by exact_mod_cast hlt
  have hcheck := (Nat.cast_le (α := ℝ)).mpr hc.2.2
  push_cast [Nat.cast_sub hlt.le] at hcheck
  have hlam := mul_le_mul_of_nonneg_left (hshort hc.1) (Nat.cast_nonneg (α := ℝ) (phaseNum D t))
  have hnext := mul_le_mul_of_nonneg_left (hn δ h ha) (Nat.cast_nonneg (α := ℝ) (phaseNum D t))
  have hpos : 0 < 143 * ((phaseDen D s t : ℝ) - phaseNum D t) + 1790 * phaseNum D t := by
    have := sub_pos.mpr hlt'
    positivity
  apply le_of_mul_le_mul_left _ hpos
  linarith only [core hD hs hq he, hlam, hcheck, hnext]

theorem sweep_step {G : Finset ℕ} {R C : ℕ}
    (hlaw : SweepLaw G) (hlong : LongPolygon)
    (h : Deficit G 2400 R C x) (hv : Lower (2400 + R + 13 * b) b p T x 0 v)
    (hc : 0 < R ∧ p + 2 ≤ b ∧ 2400 + R + 13 * b ≤ 12000) :
    Deficit G 2400 (R + 13 * b) (C + T) (x + v) := by
  intro y hy
  rcases Nat.eq_zero_or_pos (bad G 2400 (R + 13 * b) (C + T) y) with hb | hb
  · rw [hb, zero_pow (by decide : (65536 : ℕ) ≠ 0), zero_mul]
    exact Nat.zero_le _
  obtain ⟨u, hu⟩ := hlaw hlong (by decide) R C x b p T y hc.1 hc.2.1 hc.2.2 h hy hb
  have hm := hv _ _ hu
  rw [hu.1] at hm
  rw [← Nat.add_assoc 2400 R, ← scaledLoss_iff hb, Nat.cast_add]
  linarith only [hm]

end CollatzLocal.Narrow
end
