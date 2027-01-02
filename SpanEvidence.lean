module
public import SpanLow
public import CuspHeader
public import CuspSound
public import SpanPetalMasks
public import D37DeltaNovMasksHeader

/-! Mobile marks with fixed clearances. Each short section writes all lifts
of one low residue. Combining it with a complete lower header gives all units. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanLean
open _root_.CollatzLocal.Fold.Header

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000
set_option exponentiation.threshold 700000

def cap (v : ℕ) : ℕ :=
  if v=20 ∨ v=21 then 22 else SpanPetal.Cap v

theorem small (a : Cusp.Covered 180 7 9 14 (2^179) 0 4782969) : Full 253 11 27 :=
  combine_last (D:=74) (R:=5) (k:=8) (g:=6) (d:=179) (h:=14) (by decide) SpanLow.seed5 a.writes

theorem large (b : Cusp.Covered 225 7 10 14 (2^224) 0 4782969) : Full 368 10 27 :=
  combine_last (D:=144) (R:=4) (k:=9) (g:=6) (d:=224) (h:=14) (by decide) SpanLow.seed4 b.writes

theorem third (b : Cusp.Covered 225 7 10 14 (2^224) 0 4782969)
    (c : Cusp.Covered 378 8 18 13 (2^377) 0 1594323) : Full 745 17 40 :=
  combine_last (D:=368) (R:=10) (k:=17) (g:=7) (d:=377) (h:=13) (by decide) (large b) c.writes

theorem fourth (b : Cusp.Covered 225 7 10 14 (2^224) 0 4782969)
    (c : Cusp.Covered 378 8 18 13 (2^377) 0 1594323)
    (d : Cusp.Covered 811 8 24 13 (2^810) 0 1594323) : Full 1555 24 53 :=
  combine_last (D:=745) (R:=17) (k:=23) (g:=7) (d:=810) (h:=13) (by decide) (third b c) d.writes

theorem masks (a : Cusp.Covered 180 7 9 14 (2^179) 0 4782969)
    (b : Cusp.Covered 225 7 10 14 (2^224) 0 4782969)
    (c : Cusp.Covered 378 8 18 13 (2^377) 0 1594323) : SpanPetal.Masks cap := by
  have h13 : ∀ {D n : ℕ}, 275+n ≤ D → Opening.Closes 26 D n 15 275 :=
    fun h => NovMasks.close (s:=11) (L:=253) (by decide) (by decide) (small a)
      (by decide) (by decide +kernel) h
  have h15 : ∀ {D n : ℕ}, 390+n ≤ D → Opening.Closes 26 D n 16 390 :=
    fun h => NovMasks.close (s:=10) (L:=368) (by decide) (by decide) (large b)
      (by decide) (by decide +kernel) h
  have h20 : ∀ {D n : ℕ}, 776+n ≤ D → Opening.Closes 39 D n 22 776 :=
    fun h => NovMasks.close (s:=17) (L:=745) (by decide) (by decide) (third b c)
      (by decide) (by decide +kernel) h
  apply SpanPetal.update (SpanPetal.masksCap h13 h15)
  intro v _ he
  have hh : v = 20 ∨ v = 21 := by
    unfold cap at he
    split at he
    · assumption
    · contradiction
  rcases hh with rfl|rfl
  · exact ⟨by decide, h20⟩
  · exact ⟨by decide, SpanPetal.relax (by decide : 776 ≤ 855) h20⟩

#print axioms masks
#print axioms fourth
end CollatzLocal.Narrow.DensityRoute.Port.SpanLean
end
