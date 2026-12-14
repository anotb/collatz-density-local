module

public import Level.Count.Base.GateBatchMove
public import Level.Descent.Base.ShiftCode

/-! A signed running score and a bit for simultaneous survival of every prefix. -/

@[expose] public section
namespace CollatzLocal.Batch
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzPosDens.Level.FixedTime

abbrev Survives (t x : ℕ) := Above 27 43 t x

def score (t x : ℕ) := high - 1 + 43 * oddCount x t - 27 * t
def life (t x : ℕ) := if Survives t x then high else 0

variable {n t x : ℕ} {f : ℕ → ℕ}

theorem tall (ht : t ≤ 2048) : score t x < base := by
  have hh := Slide.count_le x t
  unfold score base high
  omega

theorem active_bit (ht : t ≤ 2048) :
    score t x &&& high = if 27 * t < 43 * oddCount x t then high else 0 := by
  rw [top_bit (tall ht)]
  have h : high ≤ score t x ↔ 27 * t < 43 * oddCount x t := by
    unfold score high
    omega
  simp only [h]

theorem next_life (ht : t + 1 ≤ 2048) :
    life t x &&& score (t + 1) x = life (t + 1) x := by
  rw [life, life, Nat.and_comm]
  simp only [Survives, above_step]
  by_cases h : Above 27 43 t x
  · simp only [h, ite_eq_left, true_and, active_bit ht]
  · simp [h]

theorem live_fit (t x : ℕ) : life t x < base := by
  unfold life
  split <;> decide

theorem score_move (ht : t + 1 ≤ 2048)
    (hf : Fits n (fun i => advance (f i) t)) :
    update (repeatOnes n) (vec n (fun i => score t (f i)))
      (low (repeatOnes n) (vec n (fun i => advance (f i) t))) =
      vec n (fun i => score (t + 1) (f i)) := by
  rw [update, low_eq hf, vec_mul, copies, vec_sum]
  have hh (i : ℕ) (_ : i < n) : 27 ≤ score t (f i) + 43 * (advance (f i) t % 2) := by
    unfold score high
    omega
  rw [vec_diff hh]
  refine vec_congr fun i _ => ?_
  rw [score, score, oddCount]
  unfold advance high
  omega

theorem life_move (ht : t + 1 ≤ 2048) :
    vec n (fun i => life t (f i)) &&& vec n (fun i => score (t + 1) (f i)) =
      vec n (fun i => life (t + 1) (f i)) := by
  rw [vec_mask (fun _ _ => live_fit ..) (fun _ _ => tall ht)]
  exact vec_congr fun _ _ => next_life ht

end CollatzLocal.Batch
end
