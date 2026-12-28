module
public import D37SummitRule
public import D37SummitBundle
public import D37LadderBids
public import D37LongEntrance

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open _root_.CollatzLocal.Fold.Header (Full)
open Ladder (Entry widths shares coarse)
theorem entries {T : ℕ} (hw : Seed.Noise Seed.Fluctuation.Slope.relaxed) (hf : Full T 50 87) :
    Entry widths shares 18 (Long.native T (Calendar.Raised.Pass 0)) := by
  intro i hi a ha
  obtain ⟨A,hr,hu⟩ := coarse hw i hi
  exact Long.transfer_rate (q:=340) (w:=widths i) hf (by decide) (by decide) a ha hr hu

theorem uniform {T : ℕ} (geo : Geometry) (hw : Seed.Noise Seed.Fluctuation.Slope.relaxed) (hf : Full T 50 87) :
    Cell (Long.native T (Calendar.Raised.Pass 0)) 1560 37 3470 1602896 := by
  have ht := run ready rfl (entries hw hf) geo
  unfold Lite.Valid at ht
  rwa [output.1,output.2.1,output.2.2] at ht


#print axioms entries
#print axioms uniform
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
