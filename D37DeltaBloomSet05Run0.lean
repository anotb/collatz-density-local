module
public import D37DeltaBloomSet05Table

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Orchard
set_option maxHeartbeats 38000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem q05Page0At1687 : Lite.pack q05.test 1687 18 = true := by decide +kernel
theorem q05Page0At1705 : Lite.pack q05.test 1705 18 = true := by decide +kernel
theorem q05Page0At1723 : Lite.pack q05.test 1723 18 = true := by decide +kernel
theorem q05Page0At1741 : Lite.pack q05.test 1741 18 = true := by decide +kernel
theorem q05Page0At1759 : Lite.pack q05.test 1759 18 = true := by decide +kernel
theorem q05Page0At1777 : Lite.pack q05.test 1777 18 = true := by decide +kernel
theorem q05Page0At1795 : Lite.pack q05.test 1795 18 = true := by decide +kernel
theorem q05Page0At1813 : Lite.pack q05.test 1813 18 = true := by decide +kernel
theorem q05Page0At1831 : Lite.pack q05.test 1831 18 = true := by decide +kernel
theorem q05Page0At1849 : Lite.pack q05.test 1849 18 = true := by decide +kernel
theorem q05Page0At1867 : Lite.pack q05.test 1867 18 = true := by decide +kernel
theorem q05Page0At1885 : Lite.pack q05.test 1885 18 = true := by decide +kernel
theorem q05Page0At1903 : Lite.pack q05.test 1903 18 = true := by decide +kernel
theorem q05Page0At1921 : Lite.pack q05.test 1921 18 = true := by decide +kernel
theorem q05Page0At1939 : Lite.pack q05.test 1939 18 = true := by decide +kernel
theorem q05Page0At1957 : Lite.pack q05.test 1957 18 = true := by decide +kernel
theorem q05Page0At1975 : Lite.pack q05.test 1975 18 = true := by decide +kernel
theorem q05Page0At1993 : Lite.pack q05.test 1993 18 = true := by decide +kernel
theorem q05Page0At2011 : Lite.pack q05.test 2011 18 = true := by decide +kernel
theorem q05Page0At2029 : Lite.pack q05.test 2029 18 = true := by decide +kernel
theorem q05Page0At2047 : Lite.pack q05.test 2047 18 = true := by decide +kernel
theorem q05Page0At2065 : Lite.pack q05.test 2065 18 = true := by decide +kernel
theorem q05Page0At2083 : Lite.pack q05.test 2083 18 = true := by decide +kernel
theorem q05Page0At2101 : Lite.pack q05.test 2101 18 = true := by decide +kernel
theorem q05Page0At2119 : Lite.pack q05.test 2119 18 = true := by decide +kernel
theorem q05Page0At2137 : Lite.pack q05.test 2137 18 = true := by decide +kernel
theorem q05Page0At2155 : Lite.pack q05.test 2155 18 = true := by decide +kernel
theorem q05Page0At2173 : Lite.pack q05.test 2173 18 = true := by decide +kernel
theorem q05Page0At2191 : Lite.pack q05.test 2191 18 = true := by decide +kernel
theorem q05Page0At2209 : Lite.pack q05.test 2209 18 = true := by decide +kernel
theorem q05Page0At2227 : Lite.pack q05.test 2227 18 = true := by decide +kernel
theorem q05Page0At2245 : Lite.pack q05.test 2245 18 = true := by decide +kernel
theorem q05Page0At2263 : Lite.pack q05.test 2263 18 = true := by decide +kernel
theorem q05Page0At2281 : Lite.pack q05.test 2281 18 = true := by decide +kernel
theorem q05Page0At2299 : Lite.pack q05.test 2299 18 = true := by decide +kernel
theorem q05Page0At2317 : Lite.pack q05.test 2317 18 = true := by decide +kernel
theorem q05Page0At2335 : Lite.pack q05.test 2335 18 = true := by decide +kernel
theorem q05Page0At2353 : Lite.pack q05.test 2353 18 = true := by decide +kernel
theorem q05Page0At2371 : Lite.pack q05.test 2371 18 = true := by decide +kernel
theorem q05Page0At2389 : Lite.pack q05.test 2389 18 = true := by decide +kernel
theorem q05Page0At2407 : Lite.pack q05.test 2407 18 = true := by decide +kernel
theorem q05Page0At2425 : Lite.pack q05.test 2425 18 = true := by decide +kernel
theorem q05Page0At2443 : Lite.pack q05.test 2443 18 = true := by decide +kernel
theorem q05Page0At2461 : Lite.pack q05.test 2461 18 = true := by decide +kernel
theorem q05Page0At2479 : Lite.pack q05.test 2479 18 = true := by decide +kernel
theorem q05Page0At2497 : Lite.pack q05.test 2497 18 = true := by decide +kernel
theorem q05Page0At2515 : Lite.pack q05.test 2515 12 = true := by decide +kernel

theorem q05Page0 : Lite.pack q05.test 1687 840 = true :=
  (Ladder.pair (f:=q05.test) (a:=1687) (b:=2263) (n:=576) (m:=264) rfl (Ladder.pair (f:=q05.test) (a:=1687) (b:=1975) (n:=288) (m:=288) rfl (Ladder.pair (f:=q05.test) (a:=1687) (b:=1831) (n:=144) (m:=144) rfl (Ladder.pair (f:=q05.test) (a:=1687) (b:=1759) (n:=72) (m:=72) rfl (Ladder.pair (f:=q05.test) (a:=1687) (b:=1723) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=1687) (b:=1705) (n:=18) (m:=18) rfl q05Page0At1687 q05Page0At1705) (Ladder.pair (f:=q05.test) (a:=1723) (b:=1741) (n:=18) (m:=18) rfl q05Page0At1723 q05Page0At1741)) (Ladder.pair (f:=q05.test) (a:=1759) (b:=1795) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=1759) (b:=1777) (n:=18) (m:=18) rfl q05Page0At1759 q05Page0At1777) (Ladder.pair (f:=q05.test) (a:=1795) (b:=1813) (n:=18) (m:=18) rfl q05Page0At1795 q05Page0At1813))) (Ladder.pair (f:=q05.test) (a:=1831) (b:=1903) (n:=72) (m:=72) rfl (Ladder.pair (f:=q05.test) (a:=1831) (b:=1867) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=1831) (b:=1849) (n:=18) (m:=18) rfl q05Page0At1831 q05Page0At1849) (Ladder.pair (f:=q05.test) (a:=1867) (b:=1885) (n:=18) (m:=18) rfl q05Page0At1867 q05Page0At1885)) (Ladder.pair (f:=q05.test) (a:=1903) (b:=1939) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=1903) (b:=1921) (n:=18) (m:=18) rfl q05Page0At1903 q05Page0At1921) (Ladder.pair (f:=q05.test) (a:=1939) (b:=1957) (n:=18) (m:=18) rfl q05Page0At1939 q05Page0At1957)))) (Ladder.pair (f:=q05.test) (a:=1975) (b:=2119) (n:=144) (m:=144) rfl (Ladder.pair (f:=q05.test) (a:=1975) (b:=2047) (n:=72) (m:=72) rfl (Ladder.pair (f:=q05.test) (a:=1975) (b:=2011) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=1975) (b:=1993) (n:=18) (m:=18) rfl q05Page0At1975 q05Page0At1993) (Ladder.pair (f:=q05.test) (a:=2011) (b:=2029) (n:=18) (m:=18) rfl q05Page0At2011 q05Page0At2029)) (Ladder.pair (f:=q05.test) (a:=2047) (b:=2083) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=2047) (b:=2065) (n:=18) (m:=18) rfl q05Page0At2047 q05Page0At2065) (Ladder.pair (f:=q05.test) (a:=2083) (b:=2101) (n:=18) (m:=18) rfl q05Page0At2083 q05Page0At2101))) (Ladder.pair (f:=q05.test) (a:=2119) (b:=2191) (n:=72) (m:=72) rfl (Ladder.pair (f:=q05.test) (a:=2119) (b:=2155) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=2119) (b:=2137) (n:=18) (m:=18) rfl q05Page0At2119 q05Page0At2137) (Ladder.pair (f:=q05.test) (a:=2155) (b:=2173) (n:=18) (m:=18) rfl q05Page0At2155 q05Page0At2173)) (Ladder.pair (f:=q05.test) (a:=2191) (b:=2227) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=2191) (b:=2209) (n:=18) (m:=18) rfl q05Page0At2191 q05Page0At2209) (Ladder.pair (f:=q05.test) (a:=2227) (b:=2245) (n:=18) (m:=18) rfl q05Page0At2227 q05Page0At2245))))) (Ladder.pair (f:=q05.test) (a:=2263) (b:=2407) (n:=144) (m:=120) rfl (Ladder.pair (f:=q05.test) (a:=2263) (b:=2335) (n:=72) (m:=72) rfl (Ladder.pair (f:=q05.test) (a:=2263) (b:=2299) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=2263) (b:=2281) (n:=18) (m:=18) rfl q05Page0At2263 q05Page0At2281) (Ladder.pair (f:=q05.test) (a:=2299) (b:=2317) (n:=18) (m:=18) rfl q05Page0At2299 q05Page0At2317)) (Ladder.pair (f:=q05.test) (a:=2335) (b:=2371) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=2335) (b:=2353) (n:=18) (m:=18) rfl q05Page0At2335 q05Page0At2353) (Ladder.pair (f:=q05.test) (a:=2371) (b:=2389) (n:=18) (m:=18) rfl q05Page0At2371 q05Page0At2389))) (Ladder.pair (f:=q05.test) (a:=2407) (b:=2479) (n:=72) (m:=48) rfl (Ladder.pair (f:=q05.test) (a:=2407) (b:=2443) (n:=36) (m:=36) rfl (Ladder.pair (f:=q05.test) (a:=2407) (b:=2425) (n:=18) (m:=18) rfl q05Page0At2407 q05Page0At2425) (Ladder.pair (f:=q05.test) (a:=2443) (b:=2461) (n:=18) (m:=18) rfl q05Page0At2443 q05Page0At2461)) (Ladder.pair (f:=q05.test) (a:=2479) (b:=2515) (n:=36) (m:=12) rfl (Ladder.pair (f:=q05.test) (a:=2479) (b:=2497) (n:=18) (m:=18) rfl q05Page0At2479 q05Page0At2497) q05Page0At2515))))

#print axioms q05Page0

end CollatzLocal.Narrow.DensityRoute.Port.Orchard
end
