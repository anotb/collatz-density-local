module
public import D37DeltaBloomSet10Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q10Page0At1523 : Lite.pack q10.test 1523 18 = true := by decide +kernel
theorem q10Page0At1541 : Lite.pack q10.test 1541 18 = true := by decide +kernel
theorem q10Page0At1559 : Lite.pack q10.test 1559 18 = true := by decide +kernel
theorem q10Page0At1577 : Lite.pack q10.test 1577 18 = true := by decide +kernel
theorem q10Page0At1595 : Lite.pack q10.test 1595 18 = true := by decide +kernel
theorem q10Page0At1613 : Lite.pack q10.test 1613 18 = true := by decide +kernel
theorem q10Page0At1631 : Lite.pack q10.test 1631 18 = true := by decide +kernel
theorem q10Page0At1649 : Lite.pack q10.test 1649 18 = true := by decide +kernel
theorem q10Page0At1667 : Lite.pack q10.test 1667 18 = true := by decide +kernel
theorem q10Page0At1685 : Lite.pack q10.test 1685 18 = true := by decide +kernel
theorem q10Page0At1703 : Lite.pack q10.test 1703 18 = true := by decide +kernel
theorem q10Page0At1721 : Lite.pack q10.test 1721 18 = true := by decide +kernel
theorem q10Page0At1739 : Lite.pack q10.test 1739 18 = true := by decide +kernel
theorem q10Page0At1757 : Lite.pack q10.test 1757 18 = true := by decide +kernel
theorem q10Page0At1775 : Lite.pack q10.test 1775 18 = true := by decide +kernel
theorem q10Page0At1793 : Lite.pack q10.test 1793 18 = true := by decide +kernel
theorem q10Page0At1811 : Lite.pack q10.test 1811 18 = true := by decide +kernel
theorem q10Page0At1829 : Lite.pack q10.test 1829 18 = true := by decide +kernel
theorem q10Page0At1847 : Lite.pack q10.test 1847 18 = true := by decide +kernel
theorem q10Page0At1865 : Lite.pack q10.test 1865 18 = true := by decide +kernel
theorem q10Page0At1883 : Lite.pack q10.test 1883 18 = true := by decide +kernel
theorem q10Page0At1901 : Lite.pack q10.test 1901 18 = true := by decide +kernel
theorem q10Page0At1919 : Lite.pack q10.test 1919 18 = true := by decide +kernel
theorem q10Page0At1937 : Lite.pack q10.test 1937 18 = true := by decide +kernel
theorem q10Page0At1955 : Lite.pack q10.test 1955 18 = true := by decide +kernel
theorem q10Page0At1973 : Lite.pack q10.test 1973 18 = true := by decide +kernel
theorem q10Page0At1991 : Lite.pack q10.test 1991 18 = true := by decide +kernel
theorem q10Page0At2009 : Lite.pack q10.test 2009 18 = true := by decide +kernel
theorem q10Page0At2027 : Lite.pack q10.test 2027 18 = true := by decide +kernel
theorem q10Page0At2045 : Lite.pack q10.test 2045 18 = true := by decide +kernel
theorem q10Page0At2063 : Lite.pack q10.test 2063 18 = true := by decide +kernel
theorem q10Page0At2081 : Lite.pack q10.test 2081 18 = true := by decide +kernel
theorem q10Page0At2099 : Lite.pack q10.test 2099 18 = true := by decide +kernel
theorem q10Page0At2117 : Lite.pack q10.test 2117 18 = true := by decide +kernel
theorem q10Page0At2135 : Lite.pack q10.test 2135 18 = true := by decide +kernel
theorem q10Page0At2153 : Lite.pack q10.test 2153 18 = true := by decide +kernel
theorem q10Page0At2171 : Lite.pack q10.test 2171 18 = true := by decide +kernel
theorem q10Page0At2189 : Lite.pack q10.test 2189 18 = true := by decide +kernel
theorem q10Page0At2207 : Lite.pack q10.test 2207 18 = true := by decide +kernel
theorem q10Page0At2225 : Lite.pack q10.test 2225 18 = true := by decide +kernel
theorem q10Page0At2243 : Lite.pack q10.test 2243 18 = true := by decide +kernel
theorem q10Page0At2261 : Lite.pack q10.test 2261 18 = true := by decide +kernel
theorem q10Page0At2279 : Lite.pack q10.test 2279 18 = true := by decide +kernel
theorem q10Page0At2297 : Lite.pack q10.test 2297 18 = true := by decide +kernel
theorem q10Page0At2315 : Lite.pack q10.test 2315 18 = true := by decide +kernel
theorem q10Page0At2333 : Lite.pack q10.test 2333 18 = true := by decide +kernel
theorem q10Page0At2351 : Lite.pack q10.test 2351 12 = true := by decide +kernel

theorem q10Page0 : Lite.pack q10.test 1523 840 = true :=
  (Ladder.pair (f:=q10.test) (a:=1523) (b:=2099) (n:=576) (m:=264) rfl (Ladder.pair (f:=q10.test) (a:=1523) (b:=1811) (n:=288) (m:=288) rfl (Ladder.pair (f:=q10.test) (a:=1523) (b:=1667) (n:=144) (m:=144) rfl (Ladder.pair (f:=q10.test) (a:=1523) (b:=1595) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=1523) (b:=1559) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=1523) (b:=1541) (n:=18) (m:=18) rfl q10Page0At1523 q10Page0At1541) (Ladder.pair (f:=q10.test) (a:=1559) (b:=1577) (n:=18) (m:=18) rfl q10Page0At1559 q10Page0At1577)) (Ladder.pair (f:=q10.test) (a:=1595) (b:=1631) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=1595) (b:=1613) (n:=18) (m:=18) rfl q10Page0At1595 q10Page0At1613) (Ladder.pair (f:=q10.test) (a:=1631) (b:=1649) (n:=18) (m:=18) rfl q10Page0At1631 q10Page0At1649))) (Ladder.pair (f:=q10.test) (a:=1667) (b:=1739) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=1667) (b:=1703) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=1667) (b:=1685) (n:=18) (m:=18) rfl q10Page0At1667 q10Page0At1685) (Ladder.pair (f:=q10.test) (a:=1703) (b:=1721) (n:=18) (m:=18) rfl q10Page0At1703 q10Page0At1721)) (Ladder.pair (f:=q10.test) (a:=1739) (b:=1775) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=1739) (b:=1757) (n:=18) (m:=18) rfl q10Page0At1739 q10Page0At1757) (Ladder.pair (f:=q10.test) (a:=1775) (b:=1793) (n:=18) (m:=18) rfl q10Page0At1775 q10Page0At1793)))) (Ladder.pair (f:=q10.test) (a:=1811) (b:=1955) (n:=144) (m:=144) rfl (Ladder.pair (f:=q10.test) (a:=1811) (b:=1883) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=1811) (b:=1847) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=1811) (b:=1829) (n:=18) (m:=18) rfl q10Page0At1811 q10Page0At1829) (Ladder.pair (f:=q10.test) (a:=1847) (b:=1865) (n:=18) (m:=18) rfl q10Page0At1847 q10Page0At1865)) (Ladder.pair (f:=q10.test) (a:=1883) (b:=1919) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=1883) (b:=1901) (n:=18) (m:=18) rfl q10Page0At1883 q10Page0At1901) (Ladder.pair (f:=q10.test) (a:=1919) (b:=1937) (n:=18) (m:=18) rfl q10Page0At1919 q10Page0At1937))) (Ladder.pair (f:=q10.test) (a:=1955) (b:=2027) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=1955) (b:=1991) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=1955) (b:=1973) (n:=18) (m:=18) rfl q10Page0At1955 q10Page0At1973) (Ladder.pair (f:=q10.test) (a:=1991) (b:=2009) (n:=18) (m:=18) rfl q10Page0At1991 q10Page0At2009)) (Ladder.pair (f:=q10.test) (a:=2027) (b:=2063) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2027) (b:=2045) (n:=18) (m:=18) rfl q10Page0At2027 q10Page0At2045) (Ladder.pair (f:=q10.test) (a:=2063) (b:=2081) (n:=18) (m:=18) rfl q10Page0At2063 q10Page0At2081))))) (Ladder.pair (f:=q10.test) (a:=2099) (b:=2243) (n:=144) (m:=120) rfl (Ladder.pair (f:=q10.test) (a:=2099) (b:=2171) (n:=72) (m:=72) rfl (Ladder.pair (f:=q10.test) (a:=2099) (b:=2135) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2099) (b:=2117) (n:=18) (m:=18) rfl q10Page0At2099 q10Page0At2117) (Ladder.pair (f:=q10.test) (a:=2135) (b:=2153) (n:=18) (m:=18) rfl q10Page0At2135 q10Page0At2153)) (Ladder.pair (f:=q10.test) (a:=2171) (b:=2207) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2171) (b:=2189) (n:=18) (m:=18) rfl q10Page0At2171 q10Page0At2189) (Ladder.pair (f:=q10.test) (a:=2207) (b:=2225) (n:=18) (m:=18) rfl q10Page0At2207 q10Page0At2225))) (Ladder.pair (f:=q10.test) (a:=2243) (b:=2315) (n:=72) (m:=48) rfl (Ladder.pair (f:=q10.test) (a:=2243) (b:=2279) (n:=36) (m:=36) rfl (Ladder.pair (f:=q10.test) (a:=2243) (b:=2261) (n:=18) (m:=18) rfl q10Page0At2243 q10Page0At2261) (Ladder.pair (f:=q10.test) (a:=2279) (b:=2297) (n:=18) (m:=18) rfl q10Page0At2279 q10Page0At2297)) (Ladder.pair (f:=q10.test) (a:=2315) (b:=2351) (n:=36) (m:=12) rfl (Ladder.pair (f:=q10.test) (a:=2315) (b:=2333) (n:=18) (m:=18) rfl q10Page0At2315 q10Page0At2333) q10Page0At2351))))

#print axioms q10Page0

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
