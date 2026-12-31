module
@[expose] public section
namespace CollatzLocal.WinterFloor
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000

def hop (y : Nat) := if y%2=0 then y/2 else (3*y+1)/2
def count : Nat → Nat → Nat
  | 0, y => if y=1 then 0 else 97
  | n+1, y => if y=1 then 0 else y%2 + count n (hop y)

private theorem x0 : ∀ k < 256, count 165 (2*(k+0)+1) ≤ 96 := by decide +kernel
private theorem x1 : ∀ k < 256, count 165 (2*(k+256)+1) ≤ 96 := by decide +kernel
private theorem x2 : ∀ k < 256, count 165 (2*(k+512)+1) ≤ 96 := by decide +kernel
private theorem x3 : ∀ k < 256, count 165 (2*(k+768)+1) ≤ 96 := by decide +kernel
private theorem x4 : ∀ k < 256, count 165 (2*(k+1024)+1) ≤ 96 := by decide +kernel
private theorem x5 : ∀ k < 256, count 165 (2*(k+1280)+1) ≤ 96 := by decide +kernel
private theorem x6 : ∀ k < 256, count 165 (2*(k+1536)+1) ≤ 96 := by decide +kernel
private theorem x7 : ∀ k < 256, count 165 (2*(k+1792)+1) ≤ 96 := by decide +kernel
private theorem x8 : ∀ k < 256, count 165 (2*(k+2048)+1) ≤ 96 := by decide +kernel
private theorem x9 : ∀ k < 256, count 165 (2*(k+2304)+1) ≤ 96 := by decide +kernel
private theorem x10 : ∀ k < 256, count 165 (2*(k+2560)+1) ≤ 96 := by decide +kernel
private theorem x11 : ∀ k < 256, count 165 (2*(k+2816)+1) ≤ 96 := by decide +kernel
private theorem x12 : ∀ k < 256, count 165 (2*(k+3072)+1) ≤ 96 := by decide +kernel
private theorem x13 : ∀ k < 256, count 165 (2*(k+3328)+1) ≤ 96 := by decide +kernel
private theorem x14 : ∀ k < 256, count 165 (2*(k+3584)+1) ≤ 96 := by decide +kernel
private theorem x15 : ∀ k < 256, count 165 (2*(k+3840)+1) ≤ 96 := by decide +kernel

theorem tiny (k : Nat) (hk : k < 4096) : count 165 (2*k+1) ≤ 96 := by
  by_cases h0 : k < 256
  · have v := x0 (k-0) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 0 ≤ k)] at v
  by_cases h1 : k < 512
  · have v := x1 (k-256) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 256 ≤ k)] at v
  by_cases h2 : k < 768
  · have v := x2 (k-512) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 512 ≤ k)] at v
  by_cases h3 : k < 1024
  · have v := x3 (k-768) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 768 ≤ k)] at v
  by_cases h4 : k < 1280
  · have v := x4 (k-1024) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1024 ≤ k)] at v
  by_cases h5 : k < 1536
  · have v := x5 (k-1280) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1280 ≤ k)] at v
  by_cases h6 : k < 1792
  · have v := x6 (k-1536) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1536 ≤ k)] at v
  by_cases h7 : k < 2048
  · have v := x7 (k-1792) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1792 ≤ k)] at v
  by_cases h8 : k < 2304
  · have v := x8 (k-2048) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 2048 ≤ k)] at v
  by_cases h9 : k < 2560
  · have v := x9 (k-2304) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 2304 ≤ k)] at v
  by_cases h10 : k < 2816
  · have v := x10 (k-2560) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 2560 ≤ k)] at v
  by_cases h11 : k < 3072
  · have v := x11 (k-2816) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 2816 ≤ k)] at v
  by_cases h12 : k < 3328
  · have v := x12 (k-3072) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 3072 ≤ k)] at v
  by_cases h13 : k < 3584
  · have v := x13 (k-3328) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 3328 ≤ k)] at v
  by_cases h14 : k < 3840
  · have v := x14 (k-3584) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 3584 ≤ k)] at v
  by_cases h15 : k < 4096
  · have v := x15 (k-3840) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 3840 ≤ k)] at v
  omega
#print axioms tiny
end CollatzLocal.WinterFloor
end
