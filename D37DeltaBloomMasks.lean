module
public import D37DeltaBloomPatch
public import D37DeltaQuadMarks
public import D37DeltaQuadWave
public import D37DeltaQuadLevels
public import D37DeltaWinterStepBook
public import D37DeltaNovMasks
public import D37SwiftBook
public import D37QuillBook

/-! Short and long inverse masks for the four-bit comparison. Each
header accounts for the full carry of the preceding header. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.BloomMasks
open _root_.CollatzLocal.Fold.Header
open _root_.CollatzLocal.Fold.Header.Receiver

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000

theorem bound {m v z : ℕ} (h : Angle m v z) : Clip.Radius m v ((z:ℝ)/512) := by
  rcases h with h|h
  · exact Clip.Quad.Wave.sound Clip.Quad.Wave.allRows h.1 h.2.1 h.2.2
  exact NovAngle.bound h

theorem h13 : Full 255 13 27 :=
  combine (R:=7) (k:=10) (by decide) Winter.Header.full (Covered.writes Swift.write10)
theorem h14 : Full 302 12 27 := by
  have H : Full 302 12 28 :=
    combine (R:=5) (k:=10) (by decide) full5 (Covered.writes WinterStep.write10)
  intro x hx
  obtain ⟨w,hk,ht,he⟩ := H x hx
  exact ⟨w,hk,ht,he.of_dvd (pow_dvd_pow 3 (by decide : 27 ≤ 28))⟩
theorem h15 : Full 369 11 27 :=
  combine (R:=4) (k:=10) (by decide) _root_.CollatzLocal.Narrow.Compact.full185
    (Covered.writes WinterStep.write10)

theorem h20 : Full 746 19 40 := by
  have H : Full 356 12 28 :=
    combine (R:=6) (k:=10) (by decide) full6 (Covered.writes Fleet.write10)
  exact combine (R:=12) (k:=16) (by decide) H (Covered.writes Quill.write16)

theorem h21 : Full 824 18 40 :=
  combine (R:=11) (k:=16) (by decide) h15 (Covered.writes Fleet.write16)

theorem h26 : Full 1555 26 53 := by
  have H : Full 1555 26 54 :=
    combine (R:=18) (k:=22) (by decide) h21 (Covered.writes Fleet.write22)
  intro x hx
  obtain ⟨w,hk,ht,he⟩ := H x hx
  exact ⟨w,hk,ht,he.of_dvd (pow_dvd_pow 3 (by decide : 53 ≤ 54))⟩

theorem masks {v D n : ℕ} (hv : supported v) (hD : clearance v+n ≤ D) :
    Opening.Closes (13*rank v) D n v (clearance v) := by
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact NovMasks.masks (v:=7) (by decide) hD
  · exact NovMasks.masks (v:=8) (by decide) hD
  · exact NovMasks.masks (v:=9) (by decide) hD
  · exact NovMasks.masks (v:=10) (by decide) hD
  · exact NovMasks.close (s:=13) (v:=13) (r:=26) (L:=255) (f:=275)
      (by decide) rfl h13 (by decide) (by decide +kernel) hD
  · exact NovMasks.close (s:=12) (v:=14) (r:=26) (L:=302) (f:=322)
      (by decide) rfl h14 (by decide) (by decide +kernel) hD
  · exact NovMasks.close (s:=11) (v:=15) (r:=26) (L:=369) (f:=390)
      (by decide) rfl h15 (by decide) (by decide +kernel) hD
  · exact NovMasks.close (s:=19) (v:=20) (r:=39) (L:=746) (f:=776)
      (by decide) rfl h20 (by decide) (by decide +kernel) hD
  · exact NovMasks.close (s:=18) (v:=21) (r:=39) (L:=824) (f:=855)
      (by decide) rfl h21 (by decide) (by decide +kernel) hD
  · exact NovMasks.close (s:=26) (v:=26) (r:=52) (L:=1555) (f:=1596)
      (by decide) rfl h26 (by decide) (by decide +kernel) hD
  · exact NovMasks.masks (v:=27) (by decide) hD

#print axioms masks
#print axioms bound
end CollatzLocal.Narrow.DensityRoute.Port.BloomMasks
end
