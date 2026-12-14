module

public import Level.Count.Selection.ProfileRule
import Mathlib.Tactic.IntervalCases

/-!
# The balanced-row potential recurrence through 18 rows
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_1 : potentialTest 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_2 : potentialTest 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_3 : potentialTest 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_4 : potentialTest 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_5 : potentialTest 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_6 : potentialTest 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_7 : potentialTest 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_8 : potentialTest 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_9 : potentialTest 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_10 : potentialTest 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_11 : potentialTest 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_12 : potentialTest 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_13 : potentialTest 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_14 : potentialTest 14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_15 : potentialTest 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_16 : potentialTest 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_17 : potentialTest 17 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem test_18 : potentialTest 18 = true := by decide +kernel

theorem potential_verified {n : ℕ} (hn : 0 < n) (hn' : n ≤ 18) :
    potentialTest n = true := by
  interval_cases n
  · exact test_1
  · exact test_2
  · exact test_3
  · exact test_4
  · exact test_5
  · exact test_6
  · exact test_7
  · exact test_8
  · exact test_9
  · exact test_10
  · exact test_11
  · exact test_12
  · exact test_13
  · exact test_14
  · exact test_15
  · exact test_16
  · exact test_17
  · exact test_18

theorem potential_step {n k j : ℕ} (hn : 0 < n) (hn' : n ≤ 18)
    (hk : 0 < k) (hk' : k ≤ 18 * n) (hj : j ≤ n) :
    potential n k j = potentialNext n k j :=
  potential_step_of_check (potential_verified hn hn') hk hk' hj

end CollatzLocal.Narrow.Gauss
end
