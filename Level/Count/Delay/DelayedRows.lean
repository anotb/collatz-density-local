module

public import Level.Count.Delay.DelayedLong
public import Level.Count.Delay.DelayedSweep

/-!
# Reassembly of delayed cuts at the two angular thresholds

Every centered frequency has a nonzero odd part. Short skips and the
two upper angular ranges may use a real-only cut. The lower angular
ranges use the signed kernel comparisons, and all long skips use the
common backward comparison.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed
open Finset CollatzPosDens
noncomputable section

def Cut (s u : ℕ) (a : ℤ) : Prop :=
  ∃ n ≤ delayCut s,
    ∑ j ∈ range (n+1), delayCharge (2^u * (a : ResidueGroup s)) n j ≤ 0.999

def Small : Prop := ∀ {s u : ℕ} {a : ℤ}, 41 ≤ s → s ≤ 525 → u ≤ 60 → Odd a →
  2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s → Cut s u a

def Early : Prop := ∀ {s u : ℕ} {a : ℤ}, 41 ≤ s → s ≤ 525 → 61 ≤ u → Odd a →
  2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s →
  (1 / 8 ≤ (2 : ℝ) ^ u * |(a : ℝ)| / 3 ^ s ∨
    (145 ≤ u ∧ 1 / 16 ≤ (2 : ℝ) ^ u * |(a : ℝ)| / 3 ^ s)) → Cut s u a

private theorem intermediate (low : Window.Span 299 0 2048)
    (upper : Window.Span 144 2048 4096) {s u : ℕ} {a : ℤ}
    (hs : 41 ≤ s) (ht : s ≤ 525) (hu : 61 ≤ u) (hv : u ≤ 299) (ha : Odd a)
    (hlo : Window.theta s u |a| ≤ 1 / 8)
    (hhi : 145 ≤ u → Window.theta s u |a| ≤ 1 / 16) :
    Cut s u a := by
  have hp : 0 < |a| := abs_pos.mpr (by rintro rfl; simp at ha)
  have ho : Odd |a| := by
    rcases le_total 0 a with h|h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    exact ha.neg
  have hc : Cut s u |a| := by
    rcases le_or_gt (Window.theta s u |a|) (1/16) with h|h
    · refine low s u _ hs ht hu hv ho hp ?_ ?_
      · simp only [Window.theta,Nat.cast_zero]
        positivity
      norm_num
      linarith only [h]
    have hw : u ≤ 144 := by
      by_contra hx
      exact h.not_ge (hhi (by omega))
    refine upper s u _ hs ht hu hw ho hp ?_ ?_ <;> norm_num <;> linarith only [h,hlo]
  rcases le_total 0 a with h|h
  · rwa [abs_of_nonneg h] at hc
  simpa only [Cut,abs_of_nonpos h,Int.cast_neg,mul_neg,ArcInteger.delayCharge_neg] using hc

theorem reassemble (small : Small) (early : Early) (fares : Long.Fares)
    (low : Window.Span 299 0 2048) (upper : Window.Span 144 2048 4096) :
    DelayRows 525 := by
  intro s hs ht x hx
  obtain ⟨u,a,ha,hb,_,_,rfl⟩ := Binary.center (by omega) x hx
  by_cases h₁ : u ≤ 60
  · exact small hs ht h₁ ha hb
  by_cases h₂ : 300 ≤ u
  · exact Long.long_row fares hs ht h₂ ha hb
  by_cases h₃ : 1 / 8 ≤ Window.theta s u |a| ∨
      (145 ≤ u ∧ 1 / 16 ≤ Window.theta s u |a|)
  · exact early hs ht (by omega) ha hb (by simpa only [Window.theta,Int.cast_abs] using h₃)
  exact intermediate low upper hs ht (by omega) (by omega) ha
    (le_of_not_ge fun h => h₃ (Or.inl h)) (fun hu => le_of_not_ge fun h => h₃ (Or.inr ⟨hu,h⟩))

end
end CollatzLocal.Narrow.Delayed
end
