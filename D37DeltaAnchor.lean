module
public import D37PaceEntrance

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Slim
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Lite (Witness Valid Law Advance Coarse)
open Ladder (Entry Ready)
open Finset
open Trim (Encoded)
open Summit (Cell advance SourceCell stairs first_cell)
variable {G : Finset ℕ} {k i n : ℕ} {w p : ℕ → ℕ}
theorem anchors_at {s : Witness} (hr : Ready w p k s n) (hs : s.profile = profile)
    (h : Entry w p k G) (hm : Geometry) {i : ℕ} (h₁ : i ≤ n) :
    Valid (Cell G 1560) (s.fine i) := by
  have hc (i : ℕ) (_hi : i < k) : Advance (SourceCell w G i) :=
    advance (Coarse G 340 (w i)) 340
  have hh (i : ℕ) (hi : i < k) (j : ℕ) (hj : j ≤ s.top i) :
      Valid (SourceCell w G i) (s.coarse i j) :=
    sheet_sound hr hs hi (hc _ hi) (laws hm _ 340) (first_cell hr h hi) hj
  exact fine_sound hr hs (advance G 1560) hc (laws hm G 1560) hh
    (stairs hr.terminal G) h₁



theorem anchors {T : ℕ} (geo : Geometry) (hw : Seed.Noise Seed.Fluctuation.Slope.relaxed)
    (hf : _root_.CollatzLocal.Fold.Header.Full T 50 87) :
    ∀ i ≤ peak, Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (ledger.fine i) :=
  fun _ hi => anchors_at ready rfl (entries hw hf) geo hi

#print axioms anchors
end CollatzLocal.Narrow.DensityRoute.Port.Slim
end
