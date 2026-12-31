module
public import D37DeltaIceHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E0CoreAt1601 : Lite.pack row 1601 8 = true := by decide +kernel
theorem E0CoreAt1609 : Lite.pack row 1609 8 = true := by decide +kernel
theorem E0CoreAt1617 : Lite.pack row 1617 8 = true := by decide +kernel
theorem E0CoreAt1625 : Lite.pack row 1625 8 = true := by decide +kernel
theorem E0CoreAt1633 : Lite.pack row 1633 8 = true := by decide +kernel
theorem E0CoreAt1641 : Lite.pack row 1641 8 = true := by decide +kernel
theorem E0CoreAt1649 : Lite.pack row 1649 8 = true := by decide +kernel
theorem E0CoreAt1657 : Lite.pack row 1657 8 = true := by decide +kernel
theorem E0CoreAt1665 : Lite.pack row 1665 8 = true := by decide +kernel
theorem E0CoreAt1673 : Lite.pack row 1673 8 = true := by decide +kernel
theorem E0CoreAt1681 : Lite.pack row 1681 8 = true := by decide +kernel
theorem E0CoreAt1689 : Lite.pack row 1689 8 = true := by decide +kernel
theorem E0CoreAt1697 : Lite.pack row 1697 8 = true := by decide +kernel
theorem E0CoreAt1705 : Lite.pack row 1705 8 = true := by decide +kernel
theorem E0CoreAt1713 : Lite.pack row 1713 8 = true := by decide +kernel
theorem E0CoreAt1721 : Lite.pack row 1721 8 = true := by decide +kernel
theorem E0CoreAt1729 : Lite.pack row 1729 8 = true := by decide +kernel
theorem E0CoreAt1737 : Lite.pack row 1737 8 = true := by decide +kernel
theorem E0CoreAt1745 : Lite.pack row 1745 8 = true := by decide +kernel
theorem E0CoreAt1753 : Lite.pack row 1753 8 = true := by decide +kernel
theorem E0CoreAt1761 : Lite.pack row 1761 8 = true := by decide +kernel
theorem E0CoreAt1769 : Lite.pack row 1769 8 = true := by decide +kernel
theorem E0CoreAt1777 : Lite.pack row 1777 8 = true := by decide +kernel
theorem E0CoreAt1785 : Lite.pack row 1785 8 = true := by decide +kernel
theorem E0CoreAt1793 : Lite.pack row 1793 8 = true := by decide +kernel
theorem E0CoreAt1801 : Lite.pack row 1801 8 = true := by decide +kernel
theorem E0CoreAt1809 : Lite.pack row 1809 8 = true := by decide +kernel
theorem E0CoreAt1817 : Lite.pack row 1817 8 = true := by decide +kernel
theorem E0CoreAt1825 : Lite.pack row 1825 8 = true := by decide +kernel
theorem E0CoreAt1833 : Lite.pack row 1833 8 = true := by decide +kernel
theorem E0CoreAt1841 : Lite.pack row 1841 8 = true := by decide +kernel
theorem E0CoreAt1849 : Lite.pack row 1849 8 = true := by decide +kernel
theorem E0CoreAt1857 : Lite.pack row 1857 8 = true := by decide +kernel
theorem E0CoreAt1865 : Lite.pack row 1865 8 = true := by decide +kernel
theorem E0CoreAt1873 : Lite.pack row 1873 8 = true := by decide +kernel
theorem E0CoreAt1881 : Lite.pack row 1881 8 = true := by decide +kernel
theorem E0CoreAt1889 : Lite.pack row 1889 8 = true := by decide +kernel
theorem E0CoreAt1897 : Lite.pack row 1897 8 = true := by decide +kernel
theorem E0CoreAt1905 : Lite.pack row 1905 8 = true := by decide +kernel
theorem E0CoreAt1913 : Lite.pack row 1913 8 = true := by decide +kernel
theorem E0CoreAt1921 : Lite.pack row 1921 8 = true := by decide +kernel
theorem E0CoreAt1929 : Lite.pack row 1929 8 = true := by decide +kernel
theorem E0CoreAt1937 : Lite.pack row 1937 8 = true := by decide +kernel
theorem E0CoreAt1945 : Lite.pack row 1945 8 = true := by decide +kernel
theorem E0CoreAt1953 : Lite.pack row 1953 8 = true := by decide +kernel
theorem E0CoreAt1961 : Lite.pack row 1961 8 = true := by decide +kernel
theorem E0CoreAt1969 : Lite.pack row 1969 8 = true := by decide +kernel
theorem E0CoreAt1977 : Lite.pack row 1977 8 = true := by decide +kernel
theorem E0CoreAt1985 : Lite.pack row 1985 8 = true := by decide +kernel
theorem E0CoreAt1993 : Lite.pack row 1993 8 = true := by decide +kernel
theorem E0CoreAt2001 : Lite.pack row 2001 8 = true := by decide +kernel
theorem E0CoreAt2009 : Lite.pack row 2009 8 = true := by decide +kernel
theorem E0CoreAt2017 : Lite.pack row 2017 4 = true := by decide +kernel

theorem E0Core : Lite.pack row 1601 420 = true :=
  (Ladder.pair (f:=row) (a:=1601) (b:=1809) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=1601) (b:=1705) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=1601) (b:=1649) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=1601) (b:=1625) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=1601) (b:=1609) (n:=8) (m:=16) rfl E0CoreAt1601 (Ladder.pair (f:=row) (a:=1609) (b:=1617) (n:=8) (m:=8) rfl E0CoreAt1609 E0CoreAt1617)) (Ladder.pair (f:=row) (a:=1625) (b:=1633) (n:=8) (m:=16) rfl E0CoreAt1625 (Ladder.pair (f:=row) (a:=1633) (b:=1641) (n:=8) (m:=8) rfl E0CoreAt1633 E0CoreAt1641))) (Ladder.pair (f:=row) (a:=1649) (b:=1673) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=1649) (b:=1657) (n:=8) (m:=16) rfl E0CoreAt1649 (Ladder.pair (f:=row) (a:=1657) (b:=1665) (n:=8) (m:=8) rfl E0CoreAt1657 E0CoreAt1665)) (Ladder.pair (f:=row) (a:=1673) (b:=1689) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=1673) (b:=1681) (n:=8) (m:=8) rfl E0CoreAt1673 E0CoreAt1681) (Ladder.pair (f:=row) (a:=1689) (b:=1697) (n:=8) (m:=8) rfl E0CoreAt1689 E0CoreAt1697)))) (Ladder.pair (f:=row) (a:=1705) (b:=1753) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=1705) (b:=1729) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=1705) (b:=1713) (n:=8) (m:=16) rfl E0CoreAt1705 (Ladder.pair (f:=row) (a:=1713) (b:=1721) (n:=8) (m:=8) rfl E0CoreAt1713 E0CoreAt1721)) (Ladder.pair (f:=row) (a:=1729) (b:=1737) (n:=8) (m:=16) rfl E0CoreAt1729 (Ladder.pair (f:=row) (a:=1737) (b:=1745) (n:=8) (m:=8) rfl E0CoreAt1737 E0CoreAt1745))) (Ladder.pair (f:=row) (a:=1753) (b:=1777) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=1753) (b:=1761) (n:=8) (m:=16) rfl E0CoreAt1753 (Ladder.pair (f:=row) (a:=1761) (b:=1769) (n:=8) (m:=8) rfl E0CoreAt1761 E0CoreAt1769)) (Ladder.pair (f:=row) (a:=1777) (b:=1793) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=1777) (b:=1785) (n:=8) (m:=8) rfl E0CoreAt1777 E0CoreAt1785) (Ladder.pair (f:=row) (a:=1793) (b:=1801) (n:=8) (m:=8) rfl E0CoreAt1793 E0CoreAt1801))))) (Ladder.pair (f:=row) (a:=1809) (b:=1913) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=1809) (b:=1857) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=1809) (b:=1833) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=1809) (b:=1817) (n:=8) (m:=16) rfl E0CoreAt1809 (Ladder.pair (f:=row) (a:=1817) (b:=1825) (n:=8) (m:=8) rfl E0CoreAt1817 E0CoreAt1825)) (Ladder.pair (f:=row) (a:=1833) (b:=1841) (n:=8) (m:=16) rfl E0CoreAt1833 (Ladder.pair (f:=row) (a:=1841) (b:=1849) (n:=8) (m:=8) rfl E0CoreAt1841 E0CoreAt1849))) (Ladder.pair (f:=row) (a:=1857) (b:=1881) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=1857) (b:=1865) (n:=8) (m:=16) rfl E0CoreAt1857 (Ladder.pair (f:=row) (a:=1865) (b:=1873) (n:=8) (m:=8) rfl E0CoreAt1865 E0CoreAt1873)) (Ladder.pair (f:=row) (a:=1881) (b:=1897) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=1881) (b:=1889) (n:=8) (m:=8) rfl E0CoreAt1881 E0CoreAt1889) (Ladder.pair (f:=row) (a:=1897) (b:=1905) (n:=8) (m:=8) rfl E0CoreAt1897 E0CoreAt1905)))) (Ladder.pair (f:=row) (a:=1913) (b:=1969) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=1913) (b:=1937) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=1913) (b:=1921) (n:=8) (m:=16) rfl E0CoreAt1913 (Ladder.pair (f:=row) (a:=1921) (b:=1929) (n:=8) (m:=8) rfl E0CoreAt1921 E0CoreAt1929)) (Ladder.pair (f:=row) (a:=1937) (b:=1953) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=1937) (b:=1945) (n:=8) (m:=8) rfl E0CoreAt1937 E0CoreAt1945) (Ladder.pair (f:=row) (a:=1953) (b:=1961) (n:=8) (m:=8) rfl E0CoreAt1953 E0CoreAt1961))) (Ladder.pair (f:=row) (a:=1969) (b:=1993) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=1969) (b:=1977) (n:=8) (m:=16) rfl E0CoreAt1969 (Ladder.pair (f:=row) (a:=1977) (b:=1985) (n:=8) (m:=8) rfl E0CoreAt1977 E0CoreAt1985)) (Ladder.pair (f:=row) (a:=1993) (b:=2009) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=1993) (b:=2001) (n:=8) (m:=8) rfl E0CoreAt1993 E0CoreAt2001) (Ladder.pair (f:=row) (a:=2009) (b:=2017) (n:=8) (m:=4) rfl E0CoreAt2009 E0CoreAt2017))))))

#print axioms E0Core
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
