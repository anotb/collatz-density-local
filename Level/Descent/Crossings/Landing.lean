module

public import Level.Descent.Crossings.Sources

/-! A finite first-landing theorem with an arbitrary exceptional set. -/

@[expose] public section
namespace CollatzLocal.Line
open CollatzLocal.Descent hiding weight span
open Finset CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime

def OrdinaryEntry (Y : ℕ) (U : Finset ℕ) (x : ℕ) : Prop :=
  ∃ t : ℕ, (∀ i < t, Y ≤ collatz^[i] x) ∧ collatz^[t] x < Y ∧ collatz^[t] x ∉ U

variable {Y x : ℕ} {U : Finset ℕ}

theorem back_once (hx : Y ≤ x) (h : OrdinaryEntry Y U (collatz x)) :
    OrdinaryEntry Y U x := by
  obtain ⟨t, ht, hl⟩ := h
  refine ⟨t + 1, ?_, by rwa [Function.iterate_succ_apply]⟩
  rintro (_|i) hi
  · exact hx
  rw [Function.iterate_succ_apply]
  exact ht _ (by omega)

theorem short_to_ordinary (h : Enters Y U x) : OrdinaryEntry Y U x := by
  obtain ⟨t, ht, hl⟩ := h
  induction t generalizing x with
  | zero => exact ⟨0, fun _ hi => (Nat.not_lt_zero _ hi).elim, hl⟩
  | succ t ih =>
    have hy : Y ≤ x := ht _ (by omega : 0 < t + 1)
    have st (i : ℕ) : advance x (i + 1) = advance (tmap x) i :=
      Function.iterate_succ_apply tmap i x
    rw [st] at hl
    have hw := ih (x := tmap x) (fun i hi => by rw [← st]; exact ht _ (by omega)) hl
    apply back_once hy
    by_cases he : x % 2 = 0
    · rwa [show collatz x = tmap x by simp [collatz, tmap, he]]
    apply back_once (by rw [collatz, ite_eq_right he]; omega)
    rw [two_steps he]
    exact hw

end CollatzLocal.Line

namespace CollatzLocal
open Finset Line Descent

open Classical in
/-- A finite population estimate. Count every trajectory that never enters
below Y as a failure, along with every first arrival in U. -/
theorem first_landing_rare (k Y b : ℕ) (U : Finset ℕ)
    (big : 2 ^ 40 ≤ k) (base : 2 ^ (4 * k ^ 2) ≤ Y) (small : U.card * k ^ 16 ≤ Y)
    (gap : 2 ^ (136 * k) * Y ≤ 2 ^ b) :
    k * #{x ∈ Ico (2 ^ b) (2 ^ (b + 1)) | ¬ ∃ t : ℕ, (∀ i < t, Y ≤ collatz^[i] x) ∧
      collatz^[t] x < Y ∧ collatz^[t] x ∉ U} ≤ 2 ^ 36 * 2 ^ b := by
  apply landing_count big base small gap
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  have hl := (mem_Ico.mp hx).1
  have h := (Nat.le_mul_of_pos_left Y (show 0 < 2 ^ (136 * k) by positivity)).trans (gap.trans hl)
  exact ⟨hx, h, fun ht => he (short_to_ordinary ht)⟩

end CollatzLocal
end
