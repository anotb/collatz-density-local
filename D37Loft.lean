module
public import D37LoftCore
public import D37Wall29Table

/-! Select the carry correction before choosing the lift length or its
aligned representatives. Each of the four factors is then priced on the
same aligned set. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Opening
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option exponentiation.threshold 500000

variable {G U : Finset ℕ} {k b d z j d₁ d₂ : ℕ}

theorem high64
    (slice : Slice G 1610 (13*(k-1)) (60*k+8*b) d z U)
    (hk : 0 < k) (hb : 8 ≤ b)
    (h₁ : Summit.Cell G 1560 (k-1) (b-8) d₁)
    (h₂ : Summit.Cell G 1560 (k-1) b d₂)
    (hj : j*4 ≤ d₁+d₁+d₂+d₂) :
    ∃ e ≤ 57, ∀ (m : ℕ) (L : Finset ℤ),
      Opening.Aligned U (period 1610 (13*(k-1))) d m e L →
      64 ≤ m → period 1610 (13*(k-1))*2^30 ≤ 2^m →
    ∃ W : ℕ → ℝ, (∀ i : ℕ, i ≤ 2^64 → (i:ℝ) ≤ W i) ∧
      (∀ i : ℕ, 0 < i → i ≤ 2^64 →
        Gauss.shift ((1359:ℝ)/512) ((i:ℝ)/2^64) ≤ ((i:ℝ)/2^64) * (W i/i)^4) ∧
      (∑ u ∈ L.image (rem (m-64)), cost L (m-64) m m W u) ≤
        2^(((d:ℝ)-j+1)/65536)*L.card := by
  obtain ⟨e,r,c,δ,ζ,o,l,S,he,hδ,hl,hz,h,⟨key⟩⟩ := select64 z slice.unit
  exact ⟨e,he,fun _ _ ha hm hp =>
    h64 slice ha hm hp hk hb h₁ h₂ hj he hδ hl hz h key⟩

#print axioms high64
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
