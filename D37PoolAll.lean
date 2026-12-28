module
public import D37PoolRow00
public import D37PoolRow01
public import D37PoolRow02
public import D37PoolRow03
public import D37PoolRow04
public import D37PoolRow05
public import D37PoolRow06
public import D37PoolRow07
public import D37PoolRow08
public import D37PoolRow09
public import D37PoolRow10
public import D37PoolRow11
public import D37PoolRow12
public import D37PoolRow13
public import D37PoolRow14
public import D37PoolRow15
public import D37PoolRow16
public import D37PoolRow17
public import D37PoolRow18
public import D37PoolRow19

@[expose] public section
namespace CollatzLocal.PoolRaw
set_option maxRecDepth 22000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 500000

theorem rows : ∀ i < 20, Good i := by
  intro i h
  by_cases e0 : i = 0
  · rw [e0]; exact row0
  by_cases e1 : i = 1
  · rw [e1]; exact row1
  by_cases e2 : i = 2
  · rw [e2]; exact row2
  by_cases e3 : i = 3
  · rw [e3]; exact row3
  by_cases e4 : i = 4
  · rw [e4]; exact row4
  by_cases e5 : i = 5
  · rw [e5]; exact row5
  by_cases e6 : i = 6
  · rw [e6]; exact row6
  by_cases e7 : i = 7
  · rw [e7]; exact row7
  by_cases e8 : i = 8
  · rw [e8]; exact row8
  by_cases e9 : i = 9
  · rw [e9]; exact row9
  by_cases e10 : i = 10
  · rw [e10]; exact row10
  by_cases e11 : i = 11
  · rw [e11]; exact row11
  by_cases e12 : i = 12
  · rw [e12]; exact row12
  by_cases e13 : i = 13
  · rw [e13]; exact row13
  by_cases e14 : i = 14
  · rw [e14]; exact row14
  by_cases e15 : i = 15
  · rw [e15]; exact row15
  by_cases e16 : i = 16
  · rw [e16]; exact row16
  by_cases e17 : i = 17
  · rw [e17]; exact row17
  by_cases e18 : i = 18
  · rw [e18]; exact row18
  by_cases e19 : i = 19
  · rw [e19]; exact row19
  omega

#print axioms rows
end CollatzLocal.PoolRaw
end
