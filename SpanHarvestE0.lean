module
public import SpanHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E0CoreAt1615 : Lite.pack row 1615 8 = true := by decide +kernel
theorem E0CoreAt1623 : Lite.pack row 1623 8 = true := by decide +kernel
theorem E0CoreAt1631 : Lite.pack row 1631 8 = true := by decide +kernel
theorem E0CoreAt1639 : Lite.pack row 1639 8 = true := by decide +kernel
theorem E0CoreAt1647 : Lite.pack row 1647 8 = true := by decide +kernel
theorem E0CoreAt1655 : Lite.pack row 1655 8 = true := by decide +kernel
theorem E0CoreAt1663 : Lite.pack row 1663 8 = true := by decide +kernel
theorem E0CoreAt1671 : Lite.pack row 1671 8 = true := by decide +kernel
theorem E0CoreAt1679 : Lite.pack row 1679 8 = true := by decide +kernel
theorem E0CoreAt1687 : Lite.pack row 1687 8 = true := by decide +kernel
theorem E0CoreAt1695 : Lite.pack row 1695 8 = true := by decide +kernel
theorem E0CoreAt1703 : Lite.pack row 1703 8 = true := by decide +kernel
theorem E0CoreAt1711 : Lite.pack row 1711 8 = true := by decide +kernel
theorem E0CoreAt1719 : Lite.pack row 1719 8 = true := by decide +kernel
theorem E0CoreAt1727 : Lite.pack row 1727 8 = true := by decide +kernel
theorem E0CoreAt1735 : Lite.pack row 1735 8 = true := by decide +kernel
theorem E0CoreAt1743 : Lite.pack row 1743 8 = true := by decide +kernel
theorem E0CoreAt1751 : Lite.pack row 1751 8 = true := by decide +kernel
theorem E0CoreAt1759 : Lite.pack row 1759 8 = true := by decide +kernel
theorem E0CoreAt1767 : Lite.pack row 1767 8 = true := by decide +kernel
theorem E0CoreAt1775 : Lite.pack row 1775 8 = true := by decide +kernel
theorem E0CoreAt1783 : Lite.pack row 1783 8 = true := by decide +kernel
theorem E0CoreAt1791 : Lite.pack row 1791 8 = true := by decide +kernel
theorem E0CoreAt1799 : Lite.pack row 1799 8 = true := by decide +kernel
theorem E0CoreAt1807 : Lite.pack row 1807 8 = true := by decide +kernel
theorem E0CoreAt1815 : Lite.pack row 1815 8 = true := by decide +kernel
theorem E0CoreAt1823 : Lite.pack row 1823 8 = true := by decide +kernel
theorem E0CoreAt1831 : Lite.pack row 1831 8 = true := by decide +kernel
theorem E0CoreAt1839 : Lite.pack row 1839 8 = true := by decide +kernel
theorem E0CoreAt1847 : Lite.pack row 1847 8 = true := by decide +kernel
theorem E0CoreAt1855 : Lite.pack row 1855 8 = true := by decide +kernel
theorem E0CoreAt1863 : Lite.pack row 1863 8 = true := by decide +kernel
theorem E0CoreAt1871 : Lite.pack row 1871 8 = true := by decide +kernel
theorem E0CoreAt1879 : Lite.pack row 1879 8 = true := by decide +kernel
theorem E0CoreAt1887 : Lite.pack row 1887 8 = true := by decide +kernel
theorem E0CoreAt1895 : Lite.pack row 1895 8 = true := by decide +kernel
theorem E0CoreAt1903 : Lite.pack row 1903 8 = true := by decide +kernel
theorem E0CoreAt1911 : Lite.pack row 1911 8 = true := by decide +kernel
theorem E0CoreAt1919 : Lite.pack row 1919 8 = true := by decide +kernel
theorem E0CoreAt1927 : Lite.pack row 1927 8 = true := by decide +kernel
theorem E0CoreAt1935 : Lite.pack row 1935 8 = true := by decide +kernel
theorem E0CoreAt1943 : Lite.pack row 1943 8 = true := by decide +kernel
theorem E0CoreAt1951 : Lite.pack row 1951 8 = true := by decide +kernel
theorem E0CoreAt1959 : Lite.pack row 1959 8 = true := by decide +kernel
theorem E0CoreAt1967 : Lite.pack row 1967 8 = true := by decide +kernel
theorem E0CoreAt1975 : Lite.pack row 1975 8 = true := by decide +kernel
theorem E0CoreAt1983 : Lite.pack row 1983 8 = true := by decide +kernel
theorem E0CoreAt1991 : Lite.pack row 1991 8 = true := by decide +kernel
theorem E0CoreAt1999 : Lite.pack row 1999 8 = true := by decide +kernel
theorem E0CoreAt2007 : Lite.pack row 2007 8 = true := by decide +kernel
theorem E0CoreAt2015 : Lite.pack row 2015 8 = true := by decide +kernel
theorem E0CoreAt2023 : Lite.pack row 2023 8 = true := by decide +kernel
theorem E0CoreAt2031 : Lite.pack row 2031 4 = true := by decide +kernel

theorem E0Core : Lite.pack row 1615 420 = true :=
  (Ladder.pair (f:=row) (a:=1615) (b:=1823) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=1615) (b:=1719) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=1615) (b:=1663) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=1615) (b:=1639) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=1615) (b:=1623) (n:=8) (m:=16) rfl E0CoreAt1615 (Ladder.pair (f:=row) (a:=1623) (b:=1631) (n:=8) (m:=8) rfl E0CoreAt1623 E0CoreAt1631)) (Ladder.pair (f:=row) (a:=1639) (b:=1647) (n:=8) (m:=16) rfl E0CoreAt1639 (Ladder.pair (f:=row) (a:=1647) (b:=1655) (n:=8) (m:=8) rfl E0CoreAt1647 E0CoreAt1655))) (Ladder.pair (f:=row) (a:=1663) (b:=1687) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=1663) (b:=1671) (n:=8) (m:=16) rfl E0CoreAt1663 (Ladder.pair (f:=row) (a:=1671) (b:=1679) (n:=8) (m:=8) rfl E0CoreAt1671 E0CoreAt1679)) (Ladder.pair (f:=row) (a:=1687) (b:=1703) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=1687) (b:=1695) (n:=8) (m:=8) rfl E0CoreAt1687 E0CoreAt1695) (Ladder.pair (f:=row) (a:=1703) (b:=1711) (n:=8) (m:=8) rfl E0CoreAt1703 E0CoreAt1711)))) (Ladder.pair (f:=row) (a:=1719) (b:=1767) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=1719) (b:=1743) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=1719) (b:=1727) (n:=8) (m:=16) rfl E0CoreAt1719 (Ladder.pair (f:=row) (a:=1727) (b:=1735) (n:=8) (m:=8) rfl E0CoreAt1727 E0CoreAt1735)) (Ladder.pair (f:=row) (a:=1743) (b:=1751) (n:=8) (m:=16) rfl E0CoreAt1743 (Ladder.pair (f:=row) (a:=1751) (b:=1759) (n:=8) (m:=8) rfl E0CoreAt1751 E0CoreAt1759))) (Ladder.pair (f:=row) (a:=1767) (b:=1791) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=1767) (b:=1775) (n:=8) (m:=16) rfl E0CoreAt1767 (Ladder.pair (f:=row) (a:=1775) (b:=1783) (n:=8) (m:=8) rfl E0CoreAt1775 E0CoreAt1783)) (Ladder.pair (f:=row) (a:=1791) (b:=1807) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=1791) (b:=1799) (n:=8) (m:=8) rfl E0CoreAt1791 E0CoreAt1799) (Ladder.pair (f:=row) (a:=1807) (b:=1815) (n:=8) (m:=8) rfl E0CoreAt1807 E0CoreAt1815))))) (Ladder.pair (f:=row) (a:=1823) (b:=1927) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=1823) (b:=1871) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=1823) (b:=1847) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=1823) (b:=1831) (n:=8) (m:=16) rfl E0CoreAt1823 (Ladder.pair (f:=row) (a:=1831) (b:=1839) (n:=8) (m:=8) rfl E0CoreAt1831 E0CoreAt1839)) (Ladder.pair (f:=row) (a:=1847) (b:=1855) (n:=8) (m:=16) rfl E0CoreAt1847 (Ladder.pair (f:=row) (a:=1855) (b:=1863) (n:=8) (m:=8) rfl E0CoreAt1855 E0CoreAt1863))) (Ladder.pair (f:=row) (a:=1871) (b:=1895) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=1871) (b:=1879) (n:=8) (m:=16) rfl E0CoreAt1871 (Ladder.pair (f:=row) (a:=1879) (b:=1887) (n:=8) (m:=8) rfl E0CoreAt1879 E0CoreAt1887)) (Ladder.pair (f:=row) (a:=1895) (b:=1911) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=1895) (b:=1903) (n:=8) (m:=8) rfl E0CoreAt1895 E0CoreAt1903) (Ladder.pair (f:=row) (a:=1911) (b:=1919) (n:=8) (m:=8) rfl E0CoreAt1911 E0CoreAt1919)))) (Ladder.pair (f:=row) (a:=1927) (b:=1983) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=1927) (b:=1951) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=1927) (b:=1935) (n:=8) (m:=16) rfl E0CoreAt1927 (Ladder.pair (f:=row) (a:=1935) (b:=1943) (n:=8) (m:=8) rfl E0CoreAt1935 E0CoreAt1943)) (Ladder.pair (f:=row) (a:=1951) (b:=1967) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=1951) (b:=1959) (n:=8) (m:=8) rfl E0CoreAt1951 E0CoreAt1959) (Ladder.pair (f:=row) (a:=1967) (b:=1975) (n:=8) (m:=8) rfl E0CoreAt1967 E0CoreAt1975))) (Ladder.pair (f:=row) (a:=1983) (b:=2007) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=1983) (b:=1991) (n:=8) (m:=16) rfl E0CoreAt1983 (Ladder.pair (f:=row) (a:=1991) (b:=1999) (n:=8) (m:=8) rfl E0CoreAt1991 E0CoreAt1999)) (Ladder.pair (f:=row) (a:=2007) (b:=2023) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=2007) (b:=2015) (n:=8) (m:=8) rfl E0CoreAt2007 E0CoreAt2015) (Ladder.pair (f:=row) (a:=2023) (b:=2031) (n:=8) (m:=4) rfl E0CoreAt2023 E0CoreAt2031))))))

#print axioms E0Core
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
