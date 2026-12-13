module

public import Level.Descent.Thresholds.Heights
public import Level.Descent.Thresholds.Schedule

/-! At the last useful minimum only an interval of count deviations is possible. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

variable {x i j u t : ℕ}

theorem rank_small {y n : ℕ} (hy : 128 ≤ y) (h : y < 2 ^ n) :
    Nat.log 2 y + 1 ≤ n :=
  Nat.log_lt_of_lt_pow (by omega) h

theorem lower_part (large : ∀ a, 128 ≤ advance x a)
    (hjt : j ≤ t) (hut : u ≤ t)
    (hj : Low 3 5 x j) (hu : Low 8 13 x u) (ht : Low 27 43 x t)
    (sj : advance x j < 2 ^ 2100) (su : advance x u < 2 ^ 1100)
    (hi : Low 27 43 x i) (hit : i ≤ t) (hr : Nat.log 2 (advance x i) ≤ 2928) :
    2 * oddCount x t + i + 54 * Nat.log 2 (advance x t) ≤
      2 * oddCount x i + t + 73678 := by
  let m := max i j
  let n := max m u
  have him : i ≤ m := le_max_left _ _
  have hmj : j ≤ m := le_max_right _ _
  have hmn : m ≤ n := le_max_left _ _
  have hnu : u ≤ n := le_max_right _ _
  have hnt : n ≤ t := max_le (max_le hit hjt) hut
  have hm : Low 27 43 x m := by
    rcases le_total i j with l|l
    · rw [show m = j from max_eq_right l]
      exact increase hj (by decide) (by decide)
    · rwa [show m = i from max_eq_left l]
  have hn : Low 27 43 x n := by
    rcases le_total m u with l|l
    · rw [show n = u from max_eq_right l]
      exact increase hu (by decide) (by decide)
    · rwa [show n = m from max_eq_left l]
  have sm : Nat.log 2 (advance x m) ≤ 2100 :=
    (no_rise hm hmj (large m)).trans
      (rank_small (large j) sj)
  have sn : Nat.log 2 (advance x n) ≤ 1100 :=
    (no_rise hn hnu (large n)).trans
      (rank_small (large u) su)
  have a : Shift x i m 5 := by
    rcases le_total i j with l|l
    · rw [show m = j from max_eq_right l]
      exact shift5 hj l (large _)
    · rw [show m = i from max_eq_left l]
      unfold Shift
      omega
  have b : Shift x m n 10 := by
    rcases le_total m u with l|l
    · rw [show n = u from max_eq_right l]
      exact shift10 hu l (large _)
    · rw [show n = m from max_eq_left l]
      unfold Shift
      omega
  have c := shift54 ht hnt (large _)
  unfold Shift at a b c
  omega

def Window (x t R : ℕ) : Prop :=
  t ≤ 2 * oddCount x t + 53300 ∧ 2 * oddCount x t + 54 * R ≤ t + 124000

theorem clock_window {R : ℕ} (large : ∀ a, 128 ≤ advance x a)
    (start : x < 2 ^ 238000) (hjt : j ≤ t) (hut : u ≤ t)
    (hj : Low 3 5 x j) (hu : Low 8 13 x u) (ht : Low 27 43 x t)
    (sj : advance x j < 2 ^ 2100) (su : advance x u < 2 ^ 1100)
    (hc : Controlled x t) (floor : 2 ^ R ≤ advance x t) : Window x t R := by
  have h0 : Nat.log 2 (advance x 0) ≤ 238000 :=
    Nat.le_of_succ_le (rank_small (large 0) start)
  obtain ⟨i,_,hit,hi,hr,hc'⟩ :=
    full_budget large ht hc 0 (Nat.zero_le _) (low_zero 27 43 x) h0
  have hr' : Nat.log 2 (advance x i) ≤ 2928 := by
    rcases hr with rfl|h
    · have h1 := no_rise ht hut (large _)
      have h2 := rank_small (large u) su
      omega
    · exact h
  have lo := lower ht hit (large _)
  have high := lower_part large hjt hut hj hu ht sj su hi hit hr'
  have lg := Nat.le_log_of_pow_le (by decide) floor
  have hz : oddCount x 0 = 0 := rfl
  unfold CloseDate at hc'
  unfold Window
  omega

end CollatzLocal.Descent.Record
end
