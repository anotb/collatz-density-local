module

public import Level.Descent.Times.Bottom

/-! Density one at the challenge deadlines is equivalent to the full conjecture. -/

@[expose] public section
namespace CollatzLocal.Pace
open Finset CollatzLocal.Descent CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

open Filter Topology CollatzPosDens.Level.FixedTime

private theorem all_settle (hs : ∀ x : ℕ, 0 < x → Settles x) {p : ℝ}
    (ht : Tendsto (average Settles) atTop (𝓝 p)) : p = 1 := by
  have h := lanes stable_settles ht 1 0 (by decide)
  apply tendsto_nhds_unique h
  have hv : Tendsto (proportion (fun i => True)) atTop (𝓝 1) := by
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [proportion, hn.ne']
  refine transfer (F := fun _ => True) (P := Settles) (r := 0) (u := 1) (by decide)
    (regular (show (0 : ℝ) < 1 by norm_num)) hv ?_
  exact fun x hx => ⟨fun _ => hs x (lt_trans (by decide) hx.1), fun _ => trivial⟩

end CollatzLocal.Pace

namespace CollatzLocal
open Finset Filter Topology Power Pace Descent CollatzPosDens.Level.FixedTime

open Classical in
/-- The same positive limiting fraction works in any fixed progression.
If it is 1 even on a single progression, every positive input reaches 1. -/
theorem settling_law :
    ∃ p : ℝ, 0 < p ∧ (p = 1 ↔ ∀ x : ℕ, 0 < x → ∃ t : ℕ, collatz^[t] x = 1) ∧
      ∀ u r : ℕ, r < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ, collatz^[t] (u * i + r) = 1}) : ℝ) / N)
        atTop (𝓝 p) ∧
      Tendsto (fun N : ℕ => ((#{i ∈ range N |
        ReachWithin collatz 1 (u * i + r) ⌊10.42818 * Real.log (u * i + r : ℕ)⌋₊ ∧
        ReachWithin collatzAccel 1 (oddPart (u * i + r))
           ⌊3.47606 * Real.log (u * i + r : ℕ)⌋₊}) : ℝ)
        / N) atTop (𝓝 p) := by
  obtain ⟨p, ht⟩ := stable_density stable_settles
  obtain ⟨q, hq⟩ := time_limits_free
  have h := tendsto_nhds_unique (lanes stable_settles ht 1 0 (by decide)) (hq 1 0 (by decide)).1
  subst q
  refine ⟨p, basin_pos ht, ⟨?_, fun hs => Pace.all_settle hs ht⟩, hq⟩
  rintro rfl
  exact basin_one ht

end CollatzLocal
end
