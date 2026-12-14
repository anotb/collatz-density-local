module

public import Level.Count.Comparison.GaussTableTail
public import Level.Count.Comparison.GaussTableUpper
public import Level.Count.Comparison.GaussTableLower
public import Level.Count.Comparison.GaussGrid
public import Level.Count.Comparison.GaussLog
public import Level.Count.Comparison.GaussTwo

/-!
# Certified charges at the normal quantiles

Descending from 56 ties every rounded interval to the standard normal
distribution. The same run supplies its normalization at zero. The two
arrays can therefore be used with any schedule on this grid.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss.Mesh
open LiftReplay

theorem verified : Run 31744 Grid.start 0 Lower.point0 :=
  (Tail.segment.join Upper.segment).join Lower.segment

theorem Run.entry {i j : ℕ} {s t : Grid} (h : Run i s j t)
    (hs : s.Valid (4 * i)) (a : ℕ) (hl : j ≤ a) (hr : a < i) :
    ∃ u : Grid, u.Valid (4 * a) ∧ good a u = true := by
  induction h with
  | nil => omega
  | @step i j s t ok _ ih =>
    have hnext := Grid.Valid.four (i := i) hs
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
    · exact ih hnext hl hlt
    · exact ⟨_, hnext, ok⟩

private theorem at_zero :
    (baseLo : ℝ) ≤ 2 ^ 128 * mills 0 ∧ 2 ^ 128 * mills 0 ≤ baseHi := by
  obtain ⟨s, hs, ok⟩ := verified.entry Grid.start_valid 3072 (by decide) (by decide)
  simp only [good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hl, hu⟩ := ok.2.resolve_left (fun hn => hn rfl)
  have hv := Grid.Valid.bounds (i := 3072) hs
  rw [hl, hu, show (((3072 : ℕ) : ℝ) - 3072) / 512 = 0 by norm_num] at hv
  exact hv

theorem normal_table {i : ℕ} (hi : i < 15325) :
    cdf (6 - (i : ℝ) / 512) ^ 65536 * 2 ^ bits packedLower (28 * i) 28 ≤ 1 ∧
    1 ≤ cdf (6 - (i : ℝ) / 512) ^ 65536 * 2 ^ bits packedUpper (28 * i) 28 := by
  obtain ⟨s, hs, ok⟩ := verified.entry Grid.start_valid i (Nat.zero_le _) (by omega)
  simp only [good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  have hp := ok.1.resolve_left (not_le.mpr hi)
  have hv := Grid.Valid.bounds (i := i) hs
  exact auditCell_sound log_scale.1 log_scale.2 at_zero.1 at_zero.2 hv.1 hv.2 hp

end CollatzLocal.Narrow.Gauss.Mesh
end
