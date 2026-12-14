module

public import Level.Count.Delay.DelayedShortCover
public import Level.Count.Delay.DelayedShortFast

/-! # Dyadic tests using natural arithmetic -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

def audit (d i l q n : ℕ) : Bool :=
  decide ((i + 1) * 2 ^ q ≤ 2 ^ l ∧
    (d = 0 ∨ (d = 41 ∧ 1 ≤ n ∧ n ≤ 61) ∨ (d = 92 ∧ n ≤ 16))) &&
  Fast.signedTo i l q (stop d n) &&
  (decide (d = 0) || Fast.test d n (Fast.walk i l n))

theorem audited (d i l q n : ℕ) (h : audit d i l q n = true) :
    Covered d i l := by
  apply certify (q := q) (n := n)
  simpa only [audit, certified, Fast.signedTo_eq, Fast.test_eq] using h

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000 in
-- Four odd lifts and eight dyadic intervals exhaust the zero-delay input.
private theorem zero_table :
    ∀ k < 4, ∀ i < 8, Fast.test 41 3 (Fast.walk (i + (2 * k + 1) * 2 ^ 4) 4 3) = true := by
  decide +kernel

theorem zero_costs (k : ℕ) (hk : k < 4) (i : ℕ) (hi : i < 8) :
    test 41 3 (Short.prefix (i + (2 * k + 1) * 2 ^ 4) 4 3) = true := by
  rw [← Fast.test_eq]
  exact zero_table k hk i hi

end CollatzLocal.Narrow.Delayed.Short
end
