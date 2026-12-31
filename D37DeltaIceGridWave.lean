module
public import D37DeltaIceGridRun
public import D37DeltaIcePentaCompare

/-! The checked five-bit comparison closes the radius induction. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Grid5

theorem sound {f : ℕ → ℕ} {m k z : ℕ} (h : Lite.pack (test f) 0 26908 = true)
    (hm : m ≤ 960) (hk : k ≤ 27) (he : scale*z ≤ 512*get f m k) :
    Radius m k ((z:ℝ)/512) :=
  sound_of Penta.five h hm hk he

#print axioms sound
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Grid5
end
end
