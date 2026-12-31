module
public import D37DeltaBloomSet08Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q08Page0At1612 : Lite.pack q08.test 1612 18 = true := by decide +kernel
theorem q08Page0At1630 : Lite.pack q08.test 1630 18 = true := by decide +kernel
theorem q08Page0At1648 : Lite.pack q08.test 1648 18 = true := by decide +kernel
theorem q08Page0At1666 : Lite.pack q08.test 1666 18 = true := by decide +kernel
theorem q08Page0At1684 : Lite.pack q08.test 1684 18 = true := by decide +kernel
theorem q08Page0At1702 : Lite.pack q08.test 1702 18 = true := by decide +kernel
theorem q08Page0At1720 : Lite.pack q08.test 1720 18 = true := by decide +kernel
theorem q08Page0At1738 : Lite.pack q08.test 1738 18 = true := by decide +kernel
theorem q08Page0At1756 : Lite.pack q08.test 1756 18 = true := by decide +kernel
theorem q08Page0At1774 : Lite.pack q08.test 1774 18 = true := by decide +kernel
theorem q08Page0At1792 : Lite.pack q08.test 1792 18 = true := by decide +kernel
theorem q08Page0At1810 : Lite.pack q08.test 1810 18 = true := by decide +kernel
theorem q08Page0At1828 : Lite.pack q08.test 1828 18 = true := by decide +kernel
theorem q08Page0At1846 : Lite.pack q08.test 1846 18 = true := by decide +kernel
theorem q08Page0At1864 : Lite.pack q08.test 1864 18 = true := by decide +kernel
theorem q08Page0At1882 : Lite.pack q08.test 1882 18 = true := by decide +kernel
theorem q08Page0At1900 : Lite.pack q08.test 1900 18 = true := by decide +kernel
theorem q08Page0At1918 : Lite.pack q08.test 1918 18 = true := by decide +kernel
theorem q08Page0At1936 : Lite.pack q08.test 1936 18 = true := by decide +kernel
theorem q08Page0At1954 : Lite.pack q08.test 1954 18 = true := by decide +kernel
theorem q08Page0At1972 : Lite.pack q08.test 1972 18 = true := by decide +kernel
theorem q08Page0At1990 : Lite.pack q08.test 1990 18 = true := by decide +kernel
theorem q08Page0At2008 : Lite.pack q08.test 2008 18 = true := by decide +kernel
theorem q08Page0At2026 : Lite.pack q08.test 2026 18 = true := by decide +kernel
theorem q08Page0At2044 : Lite.pack q08.test 2044 18 = true := by decide +kernel
theorem q08Page0At2062 : Lite.pack q08.test 2062 18 = true := by decide +kernel
theorem q08Page0At2080 : Lite.pack q08.test 2080 18 = true := by decide +kernel
theorem q08Page0At2098 : Lite.pack q08.test 2098 18 = true := by decide +kernel
theorem q08Page0At2116 : Lite.pack q08.test 2116 18 = true := by decide +kernel
theorem q08Page0At2134 : Lite.pack q08.test 2134 18 = true := by decide +kernel
theorem q08Page0At2152 : Lite.pack q08.test 2152 18 = true := by decide +kernel
theorem q08Page0At2170 : Lite.pack q08.test 2170 18 = true := by decide +kernel
theorem q08Page0At2188 : Lite.pack q08.test 2188 18 = true := by decide +kernel
theorem q08Page0At2206 : Lite.pack q08.test 2206 18 = true := by decide +kernel
theorem q08Page0At2224 : Lite.pack q08.test 2224 18 = true := by decide +kernel
theorem q08Page0At2242 : Lite.pack q08.test 2242 18 = true := by decide +kernel
theorem q08Page0At2260 : Lite.pack q08.test 2260 18 = true := by decide +kernel
theorem q08Page0At2278 : Lite.pack q08.test 2278 18 = true := by decide +kernel
theorem q08Page0At2296 : Lite.pack q08.test 2296 18 = true := by decide +kernel
theorem q08Page0At2314 : Lite.pack q08.test 2314 18 = true := by decide +kernel
theorem q08Page0At2332 : Lite.pack q08.test 2332 18 = true := by decide +kernel
theorem q08Page0At2350 : Lite.pack q08.test 2350 18 = true := by decide +kernel
theorem q08Page0At2368 : Lite.pack q08.test 2368 18 = true := by decide +kernel
theorem q08Page0At2386 : Lite.pack q08.test 2386 18 = true := by decide +kernel
theorem q08Page0At2404 : Lite.pack q08.test 2404 18 = true := by decide +kernel
theorem q08Page0At2422 : Lite.pack q08.test 2422 18 = true := by decide +kernel
theorem q08Page0At2440 : Lite.pack q08.test 2440 12 = true := by decide +kernel

theorem q08Page0 : Lite.pack q08.test 1612 840 = true :=
  (Ladder.pair (f:=q08.test) (a:=1612) (b:=2188) (n:=576) (m:=264) rfl (Ladder.pair (f:=q08.test) (a:=1612) (b:=1900) (n:=288) (m:=288) rfl (Ladder.pair (f:=q08.test) (a:=1612) (b:=1756) (n:=144) (m:=144) rfl (Ladder.pair (f:=q08.test) (a:=1612) (b:=1684) (n:=72) (m:=72) rfl (Ladder.pair (f:=q08.test) (a:=1612) (b:=1648) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=1612) (b:=1630) (n:=18) (m:=18) rfl q08Page0At1612 q08Page0At1630) (Ladder.pair (f:=q08.test) (a:=1648) (b:=1666) (n:=18) (m:=18) rfl q08Page0At1648 q08Page0At1666)) (Ladder.pair (f:=q08.test) (a:=1684) (b:=1720) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=1684) (b:=1702) (n:=18) (m:=18) rfl q08Page0At1684 q08Page0At1702) (Ladder.pair (f:=q08.test) (a:=1720) (b:=1738) (n:=18) (m:=18) rfl q08Page0At1720 q08Page0At1738))) (Ladder.pair (f:=q08.test) (a:=1756) (b:=1828) (n:=72) (m:=72) rfl (Ladder.pair (f:=q08.test) (a:=1756) (b:=1792) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=1756) (b:=1774) (n:=18) (m:=18) rfl q08Page0At1756 q08Page0At1774) (Ladder.pair (f:=q08.test) (a:=1792) (b:=1810) (n:=18) (m:=18) rfl q08Page0At1792 q08Page0At1810)) (Ladder.pair (f:=q08.test) (a:=1828) (b:=1864) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=1828) (b:=1846) (n:=18) (m:=18) rfl q08Page0At1828 q08Page0At1846) (Ladder.pair (f:=q08.test) (a:=1864) (b:=1882) (n:=18) (m:=18) rfl q08Page0At1864 q08Page0At1882)))) (Ladder.pair (f:=q08.test) (a:=1900) (b:=2044) (n:=144) (m:=144) rfl (Ladder.pair (f:=q08.test) (a:=1900) (b:=1972) (n:=72) (m:=72) rfl (Ladder.pair (f:=q08.test) (a:=1900) (b:=1936) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=1900) (b:=1918) (n:=18) (m:=18) rfl q08Page0At1900 q08Page0At1918) (Ladder.pair (f:=q08.test) (a:=1936) (b:=1954) (n:=18) (m:=18) rfl q08Page0At1936 q08Page0At1954)) (Ladder.pair (f:=q08.test) (a:=1972) (b:=2008) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=1972) (b:=1990) (n:=18) (m:=18) rfl q08Page0At1972 q08Page0At1990) (Ladder.pair (f:=q08.test) (a:=2008) (b:=2026) (n:=18) (m:=18) rfl q08Page0At2008 q08Page0At2026))) (Ladder.pair (f:=q08.test) (a:=2044) (b:=2116) (n:=72) (m:=72) rfl (Ladder.pair (f:=q08.test) (a:=2044) (b:=2080) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=2044) (b:=2062) (n:=18) (m:=18) rfl q08Page0At2044 q08Page0At2062) (Ladder.pair (f:=q08.test) (a:=2080) (b:=2098) (n:=18) (m:=18) rfl q08Page0At2080 q08Page0At2098)) (Ladder.pair (f:=q08.test) (a:=2116) (b:=2152) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=2116) (b:=2134) (n:=18) (m:=18) rfl q08Page0At2116 q08Page0At2134) (Ladder.pair (f:=q08.test) (a:=2152) (b:=2170) (n:=18) (m:=18) rfl q08Page0At2152 q08Page0At2170))))) (Ladder.pair (f:=q08.test) (a:=2188) (b:=2332) (n:=144) (m:=120) rfl (Ladder.pair (f:=q08.test) (a:=2188) (b:=2260) (n:=72) (m:=72) rfl (Ladder.pair (f:=q08.test) (a:=2188) (b:=2224) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=2188) (b:=2206) (n:=18) (m:=18) rfl q08Page0At2188 q08Page0At2206) (Ladder.pair (f:=q08.test) (a:=2224) (b:=2242) (n:=18) (m:=18) rfl q08Page0At2224 q08Page0At2242)) (Ladder.pair (f:=q08.test) (a:=2260) (b:=2296) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=2260) (b:=2278) (n:=18) (m:=18) rfl q08Page0At2260 q08Page0At2278) (Ladder.pair (f:=q08.test) (a:=2296) (b:=2314) (n:=18) (m:=18) rfl q08Page0At2296 q08Page0At2314))) (Ladder.pair (f:=q08.test) (a:=2332) (b:=2404) (n:=72) (m:=48) rfl (Ladder.pair (f:=q08.test) (a:=2332) (b:=2368) (n:=36) (m:=36) rfl (Ladder.pair (f:=q08.test) (a:=2332) (b:=2350) (n:=18) (m:=18) rfl q08Page0At2332 q08Page0At2350) (Ladder.pair (f:=q08.test) (a:=2368) (b:=2386) (n:=18) (m:=18) rfl q08Page0At2368 q08Page0At2386)) (Ladder.pair (f:=q08.test) (a:=2404) (b:=2440) (n:=36) (m:=12) rfl (Ladder.pair (f:=q08.test) (a:=2404) (b:=2422) (n:=18) (m:=18) rfl q08Page0At2404 q08Page0At2422) q08Page0At2440))))

#print axioms q08Page0

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
