module
public import D37DeltaIcePrior
public import D37DeltaIcePage0
public import D37DeltaIcePage700
public import D37DeltaIcePage1400
public import D37DeltaIcePage2100
public import D37DeltaIcePage2800
public import D37DeltaIcePage3500
public import D37DeltaIcePage4200
public import D37DeltaIcePage4900
public import D37DeltaIcePage5600
public import D37DeltaIcePage6300

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.IceBook
open IceFlower Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem completed : Lite.pack row 2509 6810 = true :=
  (Ladder.pair (f:=row) (a:=2509) (b:=6009) (n:=3500) (m:=3310) rfl (Ladder.pair (f:=row) (a:=2509) (b:=3909) (n:=1400) (m:=2100) rfl (Ladder.pair (f:=row) (a:=2509) (b:=3209) (n:=700) (m:=700) rfl page0 page700) (Ladder.pair (f:=row) (a:=3909) (b:=4609) (n:=700) (m:=1400) rfl page1400 (Ladder.pair (f:=row) (a:=4609) (b:=5309) (n:=700) (m:=700) rfl page2100 page2800))) (Ladder.pair (f:=row) (a:=6009) (b:=7409) (n:=1400) (m:=1910) rfl (Ladder.pair (f:=row) (a:=6009) (b:=6709) (n:=700) (m:=700) rfl page3500 page4200) (Ladder.pair (f:=row) (a:=7409) (b:=8109) (n:=700) (m:=1210) rfl page4900 (Ladder.pair (f:=row) (a:=8109) (b:=8809) (n:=700) (m:=510) rfl page5600 page6300))))

#print axioms completed
end CollatzLocal.Narrow.DensityRoute.Port.IceBook
end
