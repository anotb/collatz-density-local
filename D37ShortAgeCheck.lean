module

/-! Exhausting the clock above 1024 returns the sentinel 60. Splitting the
4096 odd inputs into short ranges limits kernel reduction memory. -/
@[expose] public section
namespace CollatzLocal.ShortAge
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def hop (y : Nat) := if y % 2 = 0 then y / 2 else (3 * y + 1) / 2

def count : Nat → Nat → Nat
  | 0, y => if y < 1024 then 0 else 60
  | n+1, y => if y < 1024 then 0 else y%2 + count n (hop y)

private theorem b512 : ∀ k < 512, count 97 (2*(k+512)+1) ≤ 59 := by decide +kernel
private theorem b1024 : ∀ k < 512, count 97 (2*(k+1024)+1) ≤ 59 := by decide +kernel
private theorem b1536 : ∀ k < 512, count 97 (2*(k+1536)+1) ≤ 59 := by decide +kernel
private theorem b2048 : ∀ k < 512, count 97 (2*(k+2048)+1) ≤ 59 := by decide +kernel
private theorem b2560 : ∀ k < 512, count 97 (2*(k+2560)+1) ≤ 59 := by decide +kernel
private theorem b3072 : ∀ k < 512, count 97 (2*(k+3072)+1) ≤ 59 := by decide +kernel
private theorem b3584 : ∀ k < 512, count 97 (2*(k+3584)+1) ≤ 59 := by decide +kernel

theorem base (k : Nat) (hk : k < 4096) : count 97 (2*k+1) ≤ 59 := by
  by_cases h : k < 512
  · rw [count,ite_eq_left (by omega : 2*k+1 < 1024)]
    decide
  by_cases h512 : k < 1024
  · have ht := b512 (k-512) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 512 ≤ k)] at ht
  by_cases h1024 : k < 1536
  · have ht := b1024 (k-1024) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1024 ≤ k)] at ht
  by_cases h1536 : k < 2048
  · have ht := b1536 (k-1536) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1536 ≤ k)] at ht
  by_cases h2048 : k < 2560
  · have ht := b2048 (k-2048) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 2048 ≤ k)] at ht
  by_cases h2560 : k < 3072
  · have ht := b2560 (k-2560) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 2560 ≤ k)] at ht
  by_cases h3072 : k < 3584
  · have ht := b3072 (k-3072) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 3072 ≤ k)] at ht
  have ht := b3584 (k-3584) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 3584 ≤ k)] at ht

#print axioms base
end CollatzLocal.ShortAge
end
