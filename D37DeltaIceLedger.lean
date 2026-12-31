module
public import D37DeltaIceSelect
public import D37DeltaIceLift
public import D37LoftFront

/-! Three charges use the same lift. Aligning the moving row thirteen
positions earlier also shortens every time comparison in the lower window. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Opening
open scoped Pointwise
set_option maxHeartbeats 2100000
set_option maxRecDepth 10000
set_option exponentiation.threshold 500000

variable {G U : Finset ℕ} {L : Finset ℤ}
    {k b d z e m j d₁ d₂ r c δ ζ o l q : ℕ} {S : Finset ℕ}

theorem book51
    (s : Slice G (q+50) (13*(k-1)) (60*k+8*b) d z U)
    (ha : Opening.Aligned U (period (q+50) (13*(k-1))) d m (e-13) L)
    (hm : 64 ≤ m) (hk : 0 < k) (hb : 6 ≤ b)
    (h₁ : Summit.Cell G q (k-1) (b-6) d₁)
    (h₂ : Summit.Cell G q (k-1) b d₂)
    (he : e ≤ 57) (hδ : e+δ ≤ 60)
    (hz : r + 3^13*1 ≡ 2^e*z [MOD 3^14])
    (h : HeaderInput e r c) (key : Correction z (e+δ) ζ o δ l S) :
    Ledger (period (q+50) (13*(k-1))) (m-64) L
      (wideSet δ o c S (rows 51 e r c)) 3 (d₁+d₂+d₂) := by
  have hel := h.low
  obtain ⟨y,hy,hy'⟩ := row_target 51 (by decide : ¬3 ∣ (1:ℕ)) hz
  have ht := scaled_ticket (a:=m-64) (b:=0) (C':=60*(k-1)+8*(b-6))
    s ha (by omega) (by omega) (by omega) hy h₁ (row_realized (c:=c) h.size hy')
  rw [scale_zero] at ht
  have hT (J : ℤ) := scaled_ticket (a:=m-64) (b:=51-δ) (C':=60*(k-1)+8*b)
    s ha (by omega) (by omega) (by omega) key.target h₂ (key.realized J)
  exact (ht.one.add (hT 0).one).add (hT (wideOffset o δ c)).one

theorem high51
    (s : Slice G (q+50) (13*(k-1)) (60*k+8*b) d z U)
    (hk : 0 < k) (hb : 6 ≤ b)
    (h₁ : Summit.Cell G q (k-1) (b-6) d₁)
    (h₂ : Summit.Cell G q (k-1) b d₂)
    (hj : j*3 ≤ d₁+d₂+d₂) :
    ∃ e ≤ 44, ∀ (m : ℕ) (L : Finset ℤ),
      Opening.Aligned U (period (q+50) (13*(k-1))) d m e L →
      64 ≤ m → period (q+50) (13*(k-1))*2^30 ≤ 2^m →
    ∃ W : ℕ → ℝ, (∀ i : ℕ, i ≤ 2^64 → (i:ℝ) ≤ W i) ∧
      (∀ i : ℕ, 0 < i → i ≤ 2^64 →
        Gauss.shift ((679:ℝ)/512) ((i:ℝ)/2^64) ≤ ((i:ℝ)/2^64) * (W i/i)^3) ∧
      (∑ u ∈ L.image (rem (m-64)), cost L (m-64) m m W u) ≤
        2^(((d:ℝ)-j+1)/65536)*L.card := by
  obtain ⟨e,r,c,δ,ζ,o,l,S,he,hδ,hc,hl,hz,h,⟨key⟩⟩ := select51 z s.unit
  refine ⟨e-13,by omega,?_⟩
  intro m L ha hm hp
  have hel := h.low
  exact Ledger.factor (r:=2) (a:=m-64) (n:=64) (F:=Gauss.shift ((679:ℝ)/512))
    ha (by unfold period;positivity) hp (by omega) hj (Gauss.shift_shape (by norm_num))
    (book51 s ha hm hk hb h₁ h₂ he hδ hz h key)
    (single51 h key (by omega) hc hl)

#print axioms book51
#print axioms high51
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
