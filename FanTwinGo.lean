module
public import FanTwinRoute
public import FanJetEnd
public import FanTideRotateRiver
public import FanTwinStart
public import D37DeltaWinterFinalReady

/-! Adjacent binary observations in both comparisons, with a shorter initial route. -/
public section
namespace CollatzLocal.Narrow.DensityRoute.TwinEnd
open Finset Port _root_.CollatzLocal.Five Stage.Physical.Clock.Shift.Gate.Code
set_option maxHeartbeats 8500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 900000

theorem finish [_root_.CollatzLocal.TritCube.Path.Fan.Tide.Pack.HighBounds]
    (hv : _root_.CollatzLocal.TritCube.Path.Fan.Tide.Twin.Valid)
    (N : ℕ) (hN : 4 ≤ N) : N ≤ 2^25715 * CollatzInterval.D N := by
  obtain ⟨E,_,suf,p⟩ := TwinStart.ready74 FinalPrice.conditions
  obtain ⟨bad,hd,hp⟩ := Fresh.twin17757 hv (Fresh.twin8271 hv p)
  obtain ⟨S,age,mass_bound,source⟩ :=
    PowerLift.river_short 17757 28145 2158 110401 bad 28143 52988 5376 54883 24847
      (by decide) (by decide) (by decide) (by decide +kernel) (hd.trans (by norm_num [show 2163=2158+4+1 by decide, pow_succ]; try positivity))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact JetEnd.ceiling (E:=E) (c:=14578) (p:=13737) (a:=68201) (b:=91082) (by decide)
    age mass_bound source hp suf
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hN

#print axioms finish
end CollatzLocal.Narrow.DensityRoute.TwinEnd
end
