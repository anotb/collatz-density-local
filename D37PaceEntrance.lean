module
public import D37PaceRule
public import D37PaceBundle
public import D37LadderBids
public import D37LongEntrance

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Slim
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open _root_.CollatzLocal.Fold.Header (Full)
open Summit (Cell)
open Ladder (Entry widths shares coarse)
theorem entries {T : ℕ} (hw : Seed.Noise Seed.Fluctuation.Slope.relaxed) (hf : Full T 50 87) :
    Entry widths shares 18 (Long.native T (Calendar.Raised.Pass 0)) := by
  intro i hi a ha
  obtain ⟨A,hr,hu⟩ := coarse hw i hi
  exact Long.transfer_rate (q:=340) (w:=widths i) hf (by decide) (by decide) a ha hr hu

theorem uniform {T : ℕ} (geo : Geometry) (hw : Seed.Noise Seed.Fluctuation.Slope.relaxed) (hf : Full T 50 87) :
    Cell (Long.native T (Calendar.Raised.Pass 0)) 1560 37 3393 1602907 := by
  have ht := run ready rfl (entries hw hf) geo
  unfold Lite.Valid at ht
  rwa [output.1,output.2.1,output.2.2] at ht


#print axioms entries
#print axioms uniform
end CollatzLocal.Narrow.DensityRoute.Port.Slim
end
