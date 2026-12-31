module
public import D37DeltaBloomSet16Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q16Page0At1354 : Lite.pack q16.test 1354 18 = true := by decide +kernel
theorem q16Page0At1372 : Lite.pack q16.test 1372 18 = true := by decide +kernel
theorem q16Page0At1390 : Lite.pack q16.test 1390 18 = true := by decide +kernel
theorem q16Page0At1408 : Lite.pack q16.test 1408 18 = true := by decide +kernel
theorem q16Page0At1426 : Lite.pack q16.test 1426 18 = true := by decide +kernel
theorem q16Page0At1444 : Lite.pack q16.test 1444 18 = true := by decide +kernel
theorem q16Page0At1462 : Lite.pack q16.test 1462 18 = true := by decide +kernel
theorem q16Page0At1480 : Lite.pack q16.test 1480 18 = true := by decide +kernel
theorem q16Page0At1498 : Lite.pack q16.test 1498 18 = true := by decide +kernel
theorem q16Page0At1516 : Lite.pack q16.test 1516 18 = true := by decide +kernel
theorem q16Page0At1534 : Lite.pack q16.test 1534 18 = true := by decide +kernel
theorem q16Page0At1552 : Lite.pack q16.test 1552 18 = true := by decide +kernel
theorem q16Page0At1570 : Lite.pack q16.test 1570 18 = true := by decide +kernel
theorem q16Page0At1588 : Lite.pack q16.test 1588 18 = true := by decide +kernel
theorem q16Page0At1606 : Lite.pack q16.test 1606 18 = true := by decide +kernel
theorem q16Page0At1624 : Lite.pack q16.test 1624 18 = true := by decide +kernel
theorem q16Page0At1642 : Lite.pack q16.test 1642 18 = true := by decide +kernel
theorem q16Page0At1660 : Lite.pack q16.test 1660 18 = true := by decide +kernel
theorem q16Page0At1678 : Lite.pack q16.test 1678 18 = true := by decide +kernel
theorem q16Page0At1696 : Lite.pack q16.test 1696 18 = true := by decide +kernel
theorem q16Page0At1714 : Lite.pack q16.test 1714 18 = true := by decide +kernel
theorem q16Page0At1732 : Lite.pack q16.test 1732 18 = true := by decide +kernel
theorem q16Page0At1750 : Lite.pack q16.test 1750 18 = true := by decide +kernel
theorem q16Page0At1768 : Lite.pack q16.test 1768 18 = true := by decide +kernel
theorem q16Page0At1786 : Lite.pack q16.test 1786 18 = true := by decide +kernel
theorem q16Page0At1804 : Lite.pack q16.test 1804 18 = true := by decide +kernel
theorem q16Page0At1822 : Lite.pack q16.test 1822 18 = true := by decide +kernel
theorem q16Page0At1840 : Lite.pack q16.test 1840 18 = true := by decide +kernel
theorem q16Page0At1858 : Lite.pack q16.test 1858 18 = true := by decide +kernel
theorem q16Page0At1876 : Lite.pack q16.test 1876 18 = true := by decide +kernel
theorem q16Page0At1894 : Lite.pack q16.test 1894 18 = true := by decide +kernel
theorem q16Page0At1912 : Lite.pack q16.test 1912 18 = true := by decide +kernel
theorem q16Page0At1930 : Lite.pack q16.test 1930 18 = true := by decide +kernel
theorem q16Page0At1948 : Lite.pack q16.test 1948 18 = true := by decide +kernel
theorem q16Page0At1966 : Lite.pack q16.test 1966 18 = true := by decide +kernel
theorem q16Page0At1984 : Lite.pack q16.test 1984 18 = true := by decide +kernel
theorem q16Page0At2002 : Lite.pack q16.test 2002 18 = true := by decide +kernel
theorem q16Page0At2020 : Lite.pack q16.test 2020 18 = true := by decide +kernel
theorem q16Page0At2038 : Lite.pack q16.test 2038 18 = true := by decide +kernel
theorem q16Page0At2056 : Lite.pack q16.test 2056 18 = true := by decide +kernel
theorem q16Page0At2074 : Lite.pack q16.test 2074 18 = true := by decide +kernel
theorem q16Page0At2092 : Lite.pack q16.test 2092 18 = true := by decide +kernel
theorem q16Page0At2110 : Lite.pack q16.test 2110 18 = true := by decide +kernel
theorem q16Page0At2128 : Lite.pack q16.test 2128 18 = true := by decide +kernel
theorem q16Page0At2146 : Lite.pack q16.test 2146 18 = true := by decide +kernel
theorem q16Page0At2164 : Lite.pack q16.test 2164 18 = true := by decide +kernel
theorem q16Page0At2182 : Lite.pack q16.test 2182 12 = true := by decide +kernel

theorem q16Page0 : Lite.pack q16.test 1354 840 = true :=
  (Ladder.pair (f:=q16.test) (a:=1354) (b:=1930) (n:=576) (m:=264) rfl (Ladder.pair (f:=q16.test) (a:=1354) (b:=1642) (n:=288) (m:=288) rfl (Ladder.pair (f:=q16.test) (a:=1354) (b:=1498) (n:=144) (m:=144) rfl (Ladder.pair (f:=q16.test) (a:=1354) (b:=1426) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=1354) (b:=1390) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=1354) (b:=1372) (n:=18) (m:=18) rfl q16Page0At1354 q16Page0At1372) (Ladder.pair (f:=q16.test) (a:=1390) (b:=1408) (n:=18) (m:=18) rfl q16Page0At1390 q16Page0At1408)) (Ladder.pair (f:=q16.test) (a:=1426) (b:=1462) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=1426) (b:=1444) (n:=18) (m:=18) rfl q16Page0At1426 q16Page0At1444) (Ladder.pair (f:=q16.test) (a:=1462) (b:=1480) (n:=18) (m:=18) rfl q16Page0At1462 q16Page0At1480))) (Ladder.pair (f:=q16.test) (a:=1498) (b:=1570) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=1498) (b:=1534) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=1498) (b:=1516) (n:=18) (m:=18) rfl q16Page0At1498 q16Page0At1516) (Ladder.pair (f:=q16.test) (a:=1534) (b:=1552) (n:=18) (m:=18) rfl q16Page0At1534 q16Page0At1552)) (Ladder.pair (f:=q16.test) (a:=1570) (b:=1606) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=1570) (b:=1588) (n:=18) (m:=18) rfl q16Page0At1570 q16Page0At1588) (Ladder.pair (f:=q16.test) (a:=1606) (b:=1624) (n:=18) (m:=18) rfl q16Page0At1606 q16Page0At1624)))) (Ladder.pair (f:=q16.test) (a:=1642) (b:=1786) (n:=144) (m:=144) rfl (Ladder.pair (f:=q16.test) (a:=1642) (b:=1714) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=1642) (b:=1678) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=1642) (b:=1660) (n:=18) (m:=18) rfl q16Page0At1642 q16Page0At1660) (Ladder.pair (f:=q16.test) (a:=1678) (b:=1696) (n:=18) (m:=18) rfl q16Page0At1678 q16Page0At1696)) (Ladder.pair (f:=q16.test) (a:=1714) (b:=1750) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=1714) (b:=1732) (n:=18) (m:=18) rfl q16Page0At1714 q16Page0At1732) (Ladder.pair (f:=q16.test) (a:=1750) (b:=1768) (n:=18) (m:=18) rfl q16Page0At1750 q16Page0At1768))) (Ladder.pair (f:=q16.test) (a:=1786) (b:=1858) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=1786) (b:=1822) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=1786) (b:=1804) (n:=18) (m:=18) rfl q16Page0At1786 q16Page0At1804) (Ladder.pair (f:=q16.test) (a:=1822) (b:=1840) (n:=18) (m:=18) rfl q16Page0At1822 q16Page0At1840)) (Ladder.pair (f:=q16.test) (a:=1858) (b:=1894) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=1858) (b:=1876) (n:=18) (m:=18) rfl q16Page0At1858 q16Page0At1876) (Ladder.pair (f:=q16.test) (a:=1894) (b:=1912) (n:=18) (m:=18) rfl q16Page0At1894 q16Page0At1912))))) (Ladder.pair (f:=q16.test) (a:=1930) (b:=2074) (n:=144) (m:=120) rfl (Ladder.pair (f:=q16.test) (a:=1930) (b:=2002) (n:=72) (m:=72) rfl (Ladder.pair (f:=q16.test) (a:=1930) (b:=1966) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=1930) (b:=1948) (n:=18) (m:=18) rfl q16Page0At1930 q16Page0At1948) (Ladder.pair (f:=q16.test) (a:=1966) (b:=1984) (n:=18) (m:=18) rfl q16Page0At1966 q16Page0At1984)) (Ladder.pair (f:=q16.test) (a:=2002) (b:=2038) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2002) (b:=2020) (n:=18) (m:=18) rfl q16Page0At2002 q16Page0At2020) (Ladder.pair (f:=q16.test) (a:=2038) (b:=2056) (n:=18) (m:=18) rfl q16Page0At2038 q16Page0At2056))) (Ladder.pair (f:=q16.test) (a:=2074) (b:=2146) (n:=72) (m:=48) rfl (Ladder.pair (f:=q16.test) (a:=2074) (b:=2110) (n:=36) (m:=36) rfl (Ladder.pair (f:=q16.test) (a:=2074) (b:=2092) (n:=18) (m:=18) rfl q16Page0At2074 q16Page0At2092) (Ladder.pair (f:=q16.test) (a:=2110) (b:=2128) (n:=18) (m:=18) rfl q16Page0At2110 q16Page0At2128)) (Ladder.pair (f:=q16.test) (a:=2146) (b:=2182) (n:=36) (m:=12) rfl (Ladder.pair (f:=q16.test) (a:=2146) (b:=2164) (n:=18) (m:=18) rfl q16Page0At2146 q16Page0At2164) q16Page0At2182))))

#print axioms q16Page0

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
