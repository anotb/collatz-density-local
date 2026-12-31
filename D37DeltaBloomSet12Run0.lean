module
public import D37DeltaBloomSet12Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q12Page0At1433 : Lite.pack q12.test 1433 18 = true := by decide +kernel
theorem q12Page0At1451 : Lite.pack q12.test 1451 18 = true := by decide +kernel
theorem q12Page0At1469 : Lite.pack q12.test 1469 18 = true := by decide +kernel
theorem q12Page0At1487 : Lite.pack q12.test 1487 18 = true := by decide +kernel
theorem q12Page0At1505 : Lite.pack q12.test 1505 18 = true := by decide +kernel
theorem q12Page0At1523 : Lite.pack q12.test 1523 18 = true := by decide +kernel
theorem q12Page0At1541 : Lite.pack q12.test 1541 18 = true := by decide +kernel
theorem q12Page0At1559 : Lite.pack q12.test 1559 18 = true := by decide +kernel
theorem q12Page0At1577 : Lite.pack q12.test 1577 18 = true := by decide +kernel
theorem q12Page0At1595 : Lite.pack q12.test 1595 18 = true := by decide +kernel
theorem q12Page0At1613 : Lite.pack q12.test 1613 18 = true := by decide +kernel
theorem q12Page0At1631 : Lite.pack q12.test 1631 18 = true := by decide +kernel
theorem q12Page0At1649 : Lite.pack q12.test 1649 18 = true := by decide +kernel
theorem q12Page0At1667 : Lite.pack q12.test 1667 18 = true := by decide +kernel
theorem q12Page0At1685 : Lite.pack q12.test 1685 18 = true := by decide +kernel
theorem q12Page0At1703 : Lite.pack q12.test 1703 18 = true := by decide +kernel
theorem q12Page0At1721 : Lite.pack q12.test 1721 18 = true := by decide +kernel
theorem q12Page0At1739 : Lite.pack q12.test 1739 18 = true := by decide +kernel
theorem q12Page0At1757 : Lite.pack q12.test 1757 18 = true := by decide +kernel
theorem q12Page0At1775 : Lite.pack q12.test 1775 18 = true := by decide +kernel
theorem q12Page0At1793 : Lite.pack q12.test 1793 18 = true := by decide +kernel
theorem q12Page0At1811 : Lite.pack q12.test 1811 18 = true := by decide +kernel
theorem q12Page0At1829 : Lite.pack q12.test 1829 18 = true := by decide +kernel
theorem q12Page0At1847 : Lite.pack q12.test 1847 18 = true := by decide +kernel
theorem q12Page0At1865 : Lite.pack q12.test 1865 18 = true := by decide +kernel
theorem q12Page0At1883 : Lite.pack q12.test 1883 18 = true := by decide +kernel
theorem q12Page0At1901 : Lite.pack q12.test 1901 18 = true := by decide +kernel
theorem q12Page0At1919 : Lite.pack q12.test 1919 18 = true := by decide +kernel
theorem q12Page0At1937 : Lite.pack q12.test 1937 18 = true := by decide +kernel
theorem q12Page0At1955 : Lite.pack q12.test 1955 18 = true := by decide +kernel
theorem q12Page0At1973 : Lite.pack q12.test 1973 18 = true := by decide +kernel
theorem q12Page0At1991 : Lite.pack q12.test 1991 18 = true := by decide +kernel
theorem q12Page0At2009 : Lite.pack q12.test 2009 18 = true := by decide +kernel
theorem q12Page0At2027 : Lite.pack q12.test 2027 18 = true := by decide +kernel
theorem q12Page0At2045 : Lite.pack q12.test 2045 18 = true := by decide +kernel
theorem q12Page0At2063 : Lite.pack q12.test 2063 18 = true := by decide +kernel
theorem q12Page0At2081 : Lite.pack q12.test 2081 18 = true := by decide +kernel
theorem q12Page0At2099 : Lite.pack q12.test 2099 18 = true := by decide +kernel
theorem q12Page0At2117 : Lite.pack q12.test 2117 18 = true := by decide +kernel
theorem q12Page0At2135 : Lite.pack q12.test 2135 18 = true := by decide +kernel
theorem q12Page0At2153 : Lite.pack q12.test 2153 18 = true := by decide +kernel
theorem q12Page0At2171 : Lite.pack q12.test 2171 18 = true := by decide +kernel
theorem q12Page0At2189 : Lite.pack q12.test 2189 18 = true := by decide +kernel
theorem q12Page0At2207 : Lite.pack q12.test 2207 18 = true := by decide +kernel
theorem q12Page0At2225 : Lite.pack q12.test 2225 18 = true := by decide +kernel
theorem q12Page0At2243 : Lite.pack q12.test 2243 18 = true := by decide +kernel
theorem q12Page0At2261 : Lite.pack q12.test 2261 12 = true := by decide +kernel

theorem q12Page0 : Lite.pack q12.test 1433 840 = true :=
  (Ladder.pair (f:=q12.test) (a:=1433) (b:=2009) (n:=576) (m:=264) rfl (Ladder.pair (f:=q12.test) (a:=1433) (b:=1721) (n:=288) (m:=288) rfl (Ladder.pair (f:=q12.test) (a:=1433) (b:=1577) (n:=144) (m:=144) rfl (Ladder.pair (f:=q12.test) (a:=1433) (b:=1505) (n:=72) (m:=72) rfl (Ladder.pair (f:=q12.test) (a:=1433) (b:=1469) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=1433) (b:=1451) (n:=18) (m:=18) rfl q12Page0At1433 q12Page0At1451) (Ladder.pair (f:=q12.test) (a:=1469) (b:=1487) (n:=18) (m:=18) rfl q12Page0At1469 q12Page0At1487)) (Ladder.pair (f:=q12.test) (a:=1505) (b:=1541) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=1505) (b:=1523) (n:=18) (m:=18) rfl q12Page0At1505 q12Page0At1523) (Ladder.pair (f:=q12.test) (a:=1541) (b:=1559) (n:=18) (m:=18) rfl q12Page0At1541 q12Page0At1559))) (Ladder.pair (f:=q12.test) (a:=1577) (b:=1649) (n:=72) (m:=72) rfl (Ladder.pair (f:=q12.test) (a:=1577) (b:=1613) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=1577) (b:=1595) (n:=18) (m:=18) rfl q12Page0At1577 q12Page0At1595) (Ladder.pair (f:=q12.test) (a:=1613) (b:=1631) (n:=18) (m:=18) rfl q12Page0At1613 q12Page0At1631)) (Ladder.pair (f:=q12.test) (a:=1649) (b:=1685) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=1649) (b:=1667) (n:=18) (m:=18) rfl q12Page0At1649 q12Page0At1667) (Ladder.pair (f:=q12.test) (a:=1685) (b:=1703) (n:=18) (m:=18) rfl q12Page0At1685 q12Page0At1703)))) (Ladder.pair (f:=q12.test) (a:=1721) (b:=1865) (n:=144) (m:=144) rfl (Ladder.pair (f:=q12.test) (a:=1721) (b:=1793) (n:=72) (m:=72) rfl (Ladder.pair (f:=q12.test) (a:=1721) (b:=1757) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=1721) (b:=1739) (n:=18) (m:=18) rfl q12Page0At1721 q12Page0At1739) (Ladder.pair (f:=q12.test) (a:=1757) (b:=1775) (n:=18) (m:=18) rfl q12Page0At1757 q12Page0At1775)) (Ladder.pair (f:=q12.test) (a:=1793) (b:=1829) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=1793) (b:=1811) (n:=18) (m:=18) rfl q12Page0At1793 q12Page0At1811) (Ladder.pair (f:=q12.test) (a:=1829) (b:=1847) (n:=18) (m:=18) rfl q12Page0At1829 q12Page0At1847))) (Ladder.pair (f:=q12.test) (a:=1865) (b:=1937) (n:=72) (m:=72) rfl (Ladder.pair (f:=q12.test) (a:=1865) (b:=1901) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=1865) (b:=1883) (n:=18) (m:=18) rfl q12Page0At1865 q12Page0At1883) (Ladder.pair (f:=q12.test) (a:=1901) (b:=1919) (n:=18) (m:=18) rfl q12Page0At1901 q12Page0At1919)) (Ladder.pair (f:=q12.test) (a:=1937) (b:=1973) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=1937) (b:=1955) (n:=18) (m:=18) rfl q12Page0At1937 q12Page0At1955) (Ladder.pair (f:=q12.test) (a:=1973) (b:=1991) (n:=18) (m:=18) rfl q12Page0At1973 q12Page0At1991))))) (Ladder.pair (f:=q12.test) (a:=2009) (b:=2153) (n:=144) (m:=120) rfl (Ladder.pair (f:=q12.test) (a:=2009) (b:=2081) (n:=72) (m:=72) rfl (Ladder.pair (f:=q12.test) (a:=2009) (b:=2045) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=2009) (b:=2027) (n:=18) (m:=18) rfl q12Page0At2009 q12Page0At2027) (Ladder.pair (f:=q12.test) (a:=2045) (b:=2063) (n:=18) (m:=18) rfl q12Page0At2045 q12Page0At2063)) (Ladder.pair (f:=q12.test) (a:=2081) (b:=2117) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=2081) (b:=2099) (n:=18) (m:=18) rfl q12Page0At2081 q12Page0At2099) (Ladder.pair (f:=q12.test) (a:=2117) (b:=2135) (n:=18) (m:=18) rfl q12Page0At2117 q12Page0At2135))) (Ladder.pair (f:=q12.test) (a:=2153) (b:=2225) (n:=72) (m:=48) rfl (Ladder.pair (f:=q12.test) (a:=2153) (b:=2189) (n:=36) (m:=36) rfl (Ladder.pair (f:=q12.test) (a:=2153) (b:=2171) (n:=18) (m:=18) rfl q12Page0At2153 q12Page0At2171) (Ladder.pair (f:=q12.test) (a:=2189) (b:=2207) (n:=18) (m:=18) rfl q12Page0At2189 q12Page0At2207)) (Ladder.pair (f:=q12.test) (a:=2225) (b:=2261) (n:=36) (m:=12) rfl (Ladder.pair (f:=q12.test) (a:=2225) (b:=2243) (n:=18) (m:=18) rfl q12Page0At2225 q12Page0At2243) q12Page0At2261))))

#print axioms q12Page0

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
