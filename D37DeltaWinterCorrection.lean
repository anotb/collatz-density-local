module
public import D37LoftFront
public import D37Wall29Growth
public import Level.Five.GateNarrowProfileInterval
public import D37Wall29Table

/-! Two complete rank-thirteen rows pay the older cell with eight fewer
budget units. A pair of correction rows uses the unshortened prior cell.
All four factors refer to the same projected slice. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Opening
open scoped Pointwise
set_option maxHeartbeats 2100000
set_option maxRecDepth 10000
set_option exponentiation.threshold 500000

variable {G U : Finset ℕ} {L : Finset ℤ}
    {k b d z e m j d₁ d₂ r c δ ζ o l : ℕ} {S : Finset ℕ}

theorem ledger64Coarse
    (slice : Slice G 390 (13*(k-1)) (60*k+8*b) d z U)
    (ha : Opening.Aligned U (period 390 (13*(k-1))) d m e L)
    (hm : 64 ≤ m) (hk : 0 < k) (hb : 8 ≤ b)
    (h₁ : Summit.Cell G 340 (k-1) (b-8) d₁)
    (h₂ : Summit.Cell G 340 (k-1) b d₂)
    (he : e ≤ 57) (hδ : e+δ ≤ 60)
    (hz : r + 3^13*1 ≡ 2^e*z [MOD 3^14])
    (h : HeaderInput e r c) (key : Correction z (e+δ) ζ o δ l S) :
    Ledger (period 390 (13*(k-1))) (m-64) L
      (corrected 64 δ o c S (twice (rows 64 e r c))) 4 (d₁+d₁+d₂+d₂) := by
  have ht := row_ticket (a:=m-64) (b:=0) (n:=64)
    (C':=60*(k-1)+8*(b-8)) (d':=d₁) slice ha (by decide) (by omega)
    (by omega) h₁ h.size (by decide : ¬3 ∣ (1:ℕ)) hz c
  rw [scale_zero] at ht
  exact Ledger.repair (a:=m-64) (n:=64) (b:=δ) (a':=e+δ)
    (C':=60*(k-1)+8*b) (d':=d₂) slice ha (by decide) (by omega)
    (by omega) rfl (by omega) h₂ key (ht.one.add ht.one) c

theorem h64Coarse
    (slice : Slice G 390 (13*(k-1)) (60*k+8*b) d z U)
    (ha : Opening.Aligned U (period 390 (13*(k-1))) d m e L)
    (hm : 64 ≤ m) (hp : period 390 (13*(k-1))*2^30 ≤ 2^m)
    (hk : 0 < k) (hb : 8 ≤ b)
    (h₁ : Summit.Cell G 340 (k-1) (b-8) d₁)
    (h₂ : Summit.Cell G 340 (k-1) b d₂)
    (hj : j*4 ≤ d₁+d₁+d₂+d₂)
    (he : e ≤ 57) (hδ : e+δ ≤ 60) (hl : 6*c+26 < l)
    (hz : r + 3^13*1 ≡ 2^e*z [MOD 3^14])
    (h : HeaderInput e r c) (key : Correction z (e+δ) ζ o δ l S) :
    ∃ W : ℕ → ℝ, (∀ i : ℕ, i ≤ 2^64 → (i:ℝ) ≤ W i) ∧
      (∀ i : ℕ, 0 < i → i ≤ 2^64 →
        Gauss.shift ((1359:ℝ)/512) ((i:ℝ)/2^64) ≤ ((i:ℝ)/2^64) * (W i/i)^4) ∧
      (∑ u ∈ L.image (rem (m-64)), cost L (m-64) m m W u) ≤
        2^(((d:ℝ)-j+1)/65536)*L.card := by
  exact Ledger.factor (r:=3) (a:=m-64) (n:=64) (F:=Gauss.shift ((1359:ℝ)/512))
    ha (by unfold period;positivity) hp (by omega) hj (Gauss.shift_shape (by norm_num))
    (ledger64Coarse slice ha hm hk hb h₁ h₂ he hδ hz h key)
    (corrected64 h key (by omega) hl)

theorem h64Coarse_strong
    (slice : Slice G 390 (13*(k-1)) (60*k+8*b) d z U)
    (ha : Opening.Aligned U (period 390 (13*(k-1))) d m e L)
    (hm : 64 ≤ m) (hp : period 390 (13*(k-1))*2^30 ≤ 2^m)
    (hk : 0 < k) (hb : 8 ≤ b)
    (h₁ : Summit.Cell G 340 (k-1) (b-8) d₁)
    (h₂ : Summit.Cell G 340 (k-1) b d₂)
    (hj : j*4 ≤ d₁+d₁+d₂+d₂)
    (he : e ≤ 57) (hδ : e+δ ≤ 60) (hl : 6*c+26 < l)
    (hz : r + 3^13*1 ≡ 2^e*z [MOD 3^14])
    (h : HeaderInput e r c) (key : Correction z (e+δ) ζ o δ l S) :
    ∃ W : ℕ → ℝ, (∀ i : ℕ, i ≤ 2^64 → (i:ℝ) ≤ W i) ∧
      (∀ i : ℕ, 0 < i → i ≤ 2^64 →
        Gauss.shift ((1360:ℝ)/512) ((i:ℝ)/2^64) ≤ ((i:ℝ)/2^64) * (W i/i)^4) ∧
      (∑ u ∈ L.image (rem (m-64)), cost L (m-64) m m W u) ≤
        2^(((d:ℝ)-j+1)/65536)*L.card := by
  exact Ledger.factor (r:=3) (a:=m-64) (n:=64) (F:=Gauss.shift ((1360:ℝ)/512))
    ha (by unfold period;positivity) hp (by omega) hj (Gauss.shift_shape (by norm_num))
    (ledger64Coarse slice ha hm hk hb h₁ h₂ he hδ hz h key)
    (corrected64_strong h key (by omega) hl)

#print axioms ledger64Coarse
#print axioms h64Coarse
#print axioms h64Coarse_strong
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end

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

theorem high64CoarseCoarse
    (slice : Slice G 390 (13*(k-1)) (60*k+8*b) d z U)
    (hk : 0 < k) (hb : 8 ≤ b)
    (h₁ : Summit.Cell G 340 (k-1) (b-8) d₁)
    (h₂ : Summit.Cell G 340 (k-1) b d₂)
    (hj : j*4 ≤ d₁+d₁+d₂+d₂) :
    ∃ e ≤ 57, ∀ (m : ℕ) (L : Finset ℤ),
      Opening.Aligned U (period 390 (13*(k-1))) d m e L →
      64 ≤ m → period 390 (13*(k-1))*2^30 ≤ 2^m →
    ∃ W : ℕ → ℝ, (∀ i : ℕ, i ≤ 2^64 → (i:ℝ) ≤ W i) ∧
      (∀ i : ℕ, 0 < i → i ≤ 2^64 →
        Gauss.shift ((1359:ℝ)/512) ((i:ℝ)/2^64) ≤ ((i:ℝ)/2^64) * (W i/i)^4) ∧
      (∑ u ∈ L.image (rem (m-64)), cost L (m-64) m m W u) ≤
        2^(((d:ℝ)-j+1)/65536)*L.card := by
  obtain ⟨e,r,c,δ,ζ,o,l,S,he,hδ,hl,hz,h,⟨key⟩⟩ := select64 z slice.unit
  exact ⟨e,he,fun _ _ ha hm hp =>
    h64Coarse slice ha hm hp hk hb h₁ h₂ hj he hδ hl hz h key⟩

#print axioms high64CoarseCoarse
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
