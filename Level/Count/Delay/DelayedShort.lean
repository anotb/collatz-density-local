module

public import Level.Count.Delay.DelayedShortBands

/-!
# Signed last updates for short delays

The four dyadic covers span [0,1/2]. Late delays use the ordinary
prefix on the outer bands. At delay zero the first three digits of
the odd lift suffice, so there are only four possible lifts.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed
open Finset CollatzPosDens ArcInteger

namespace Short
noncomputable section

variable {s u : ℕ} {a : ℤ}

theorem zero_success (hs : 41 ≤ s) (ha : Odd a) (ha' : 0 < a)
    (hb : 2 ^ (0 + 1) * a ≤ (3 : ℤ) ^ s) : Success s 0 a := by
  obtain ⟨i, hi, _, hl, hr⟩ := real_cell (u := 0) (show 0 < 8 by decide) ha' hb
  have hx : Cell ((2 : ℝ) ^ 0 * a / 3 ^ s) i 4 := by
    norm_num at hl hr
    norm_num [Cell]
    exact ⟨hl, hr⟩
  obtain ⟨p, hp, hp', he⟩ := hx.point
  obtain ⟨b, _, ho, hdiv⟩ := odd_lift s ha
  have hr' := Nat.odd_iff.mp ho
  let k := (b % 8) / 2
  have hk : k < 4 := by unfold k; omega
  have hb' : b % 2 ^ 3 = 2 * k + 1 := by unfold k; norm_num; omega
  have hm := enclose (n := 3) hp hp'
    (fun t ht => match_lift hdiv he (show 3 ≤ 17 by decide) (show t < 0 + 3 from ht))
  refine cost_bound (show Eligible 41 3 from Or.inl (by decide)) hs hp hp' hm ?_
  rw [hb']
  exact zero_costs k hk i hi

theorem positive (hs : 41 ≤ s) (ha : Odd a) (ha' : 0 < a)
    (hb : 2 ^ (u + 1) * a ≤ (3 : ℤ) ^ s)
    (hu : u ≤ 60 ∨ 1 / 8 ≤ (2 : ℝ) ^ u * a / 3 ^ s ∨
      (145 ≤ u ∧ 1 / 16 ≤ (2 : ℝ) ^ u * a / 3 ^ s)) :
    Success s u a := by
  rcases Nat.eq_zero_or_pos u with rfl | hpos
  · exact zero_success hs ha ha' hb
  let θ := (2 : ℝ) ^ u * a / 3 ^ s
  have hh : θ ≤ 1 / 2 := by
    have h : (2 : ℝ) ^ (u + 1) * a ≤ 3 ^ s := by exact_mod_cast hb
    rw [pow_succ] at h
    unfold θ
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_right_comm]
    exact h
  change u ≤ 60 ∨ 1 / 8 ≤ θ ∨ (145 ≤ u ∧ 1 / 16 ≤ θ) at hu
  rcases lt_or_ge θ (1 / 16) with h | h
  · have hu' : u ≤ 60 := by
      rcases hu with h₁ | h₁ | h₁
      · exact h₁
      · linarith only [h, h₁]
      exact absurd h₁.2 (not_le.mpr h)
    apply inner hs ha ha' hpos (.inl hu')
    change Cell θ 0 4
    norm_num [Cell]
    exact ⟨by unfold θ; positivity, h.le⟩
  rcases lt_or_ge θ (1 / 8) with h' | h'
  · have hu' : u ≤ 60 ∨ 145 ≤ u := by
      rcases hu with h₁ | h₁ | h₁
      · exact Or.inl h₁
      · exact absurd h₁ (not_le.mpr h')
      · exact Or.inr h₁.1
    apply middle hs ha ha' hpos (by omega)
    change Cell θ 1 4
    norm_num [Cell]
    exact ⟨h, by linarith⟩
  rcases le_total θ (1 / 4) with h'' | h''
  · apply outerLeft hs ha ha' hpos (by omega)
    change Cell θ 1 3
    norm_num [Cell]
    exact ⟨h', by linarith⟩
  apply outerRight hs ha ha' hpos (by omega)
  change Cell θ 1 2
  norm_num [Cell]
  exact ⟨h'', by linarith⟩

theorem centered (hs : 41 ≤ s) (ha : Odd a)
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    (hu : u ≤ 60 ∨ 1 / 8 ≤ (2 : ℝ) ^ u * |(a : ℝ)| / 3 ^ s ∨
      (145 ≤ u ∧ 1 / 16 ≤ (2 : ℝ) ^ u * |(a : ℝ)| / 3 ^ s)) :
    Success s u a := by
  have hp : 0 < |a| := abs_pos.mpr (by rintro rfl; simp at ha)
  have hao : Odd |a| := by
    rcases le_total 0 a with h | h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    exact ha.neg
  have h := positive hs hao hp hb (by simpa only [Int.cast_abs] using hu)
  rcases le_total 0 a with hv | hv
  · rwa [abs_of_nonneg hv] at h
  simpa only [Success, abs_of_nonpos hv, Int.cast_neg, mul_neg, delayCharge_neg] using h

theorem triggers (hs : 41 ≤ s) (_ht : s ≤ 525) (_hu : 61 ≤ u) (ha : Odd a)
    (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    (htheta : 1 / 8 ≤ (2 : ℝ) ^ u * |(a : ℝ)| / 3 ^ s ∨
      (145 ≤ u ∧ 1 / 16 ≤ (2 : ℝ) ^ u * |(a : ℝ)| / 3 ^ s)) :
    ∃ n ≤ delayCut s,
      ∑ j ∈ range (n + 1), delayCharge (2 ^ u * (a : ResidueGroup s)) n j ≤ 0.999 :=
  centered hs ha hb (Or.inr htheta)

end
end Short

theorem sign_row {s u : ℕ} {a : ℤ} (hs : 41 ≤ s) (_ht : s ≤ 525)
    (hu : u ≤ 60) (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    ∃ n ≤ delayCut s,
      ∑ j ∈ range (n + 1), delayCharge (2 ^ u * (a : ResidueGroup s)) n j ≤ 0.999 :=
  Short.centered hs ha hb (Or.inl hu)

end CollatzLocal.Narrow.Delayed
end
