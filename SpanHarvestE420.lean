module
public import SpanHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E420CoreAt2035 : Lite.pack row 2035 8 = true := by decide +kernel
theorem E420CoreAt2043 : Lite.pack row 2043 8 = true := by decide +kernel
theorem E420CoreAt2051 : Lite.pack row 2051 8 = true := by decide +kernel
theorem E420CoreAt2059 : Lite.pack row 2059 8 = true := by decide +kernel
theorem E420CoreAt2067 : Lite.pack row 2067 8 = true := by decide +kernel
theorem E420CoreAt2075 : Lite.pack row 2075 8 = true := by decide +kernel
theorem E420CoreAt2083 : Lite.pack row 2083 8 = true := by decide +kernel
theorem E420CoreAt2091 : Lite.pack row 2091 8 = true := by decide +kernel
theorem E420CoreAt2099 : Lite.pack row 2099 8 = true := by decide +kernel
theorem E420CoreAt2107 : Lite.pack row 2107 8 = true := by decide +kernel
theorem E420CoreAt2115 : Lite.pack row 2115 8 = true := by decide +kernel
theorem E420CoreAt2123 : Lite.pack row 2123 8 = true := by decide +kernel
theorem E420CoreAt2131 : Lite.pack row 2131 8 = true := by decide +kernel
theorem E420CoreAt2139 : Lite.pack row 2139 8 = true := by decide +kernel
theorem E420CoreAt2147 : Lite.pack row 2147 8 = true := by decide +kernel
theorem E420CoreAt2155 : Lite.pack row 2155 8 = true := by decide +kernel
theorem E420CoreAt2163 : Lite.pack row 2163 8 = true := by decide +kernel
theorem E420CoreAt2171 : Lite.pack row 2171 8 = true := by decide +kernel
theorem E420CoreAt2179 : Lite.pack row 2179 8 = true := by decide +kernel
theorem E420CoreAt2187 : Lite.pack row 2187 8 = true := by decide +kernel
theorem E420CoreAt2195 : Lite.pack row 2195 8 = true := by decide +kernel
theorem E420CoreAt2203 : Lite.pack row 2203 8 = true := by decide +kernel
theorem E420CoreAt2211 : Lite.pack row 2211 8 = true := by decide +kernel
theorem E420CoreAt2219 : Lite.pack row 2219 8 = true := by decide +kernel
theorem E420CoreAt2227 : Lite.pack row 2227 8 = true := by decide +kernel
theorem E420CoreAt2235 : Lite.pack row 2235 8 = true := by decide +kernel
theorem E420CoreAt2243 : Lite.pack row 2243 8 = true := by decide +kernel
theorem E420CoreAt2251 : Lite.pack row 2251 8 = true := by decide +kernel
theorem E420CoreAt2259 : Lite.pack row 2259 8 = true := by decide +kernel
theorem E420CoreAt2267 : Lite.pack row 2267 8 = true := by decide +kernel
theorem E420CoreAt2275 : Lite.pack row 2275 8 = true := by decide +kernel
theorem E420CoreAt2283 : Lite.pack row 2283 8 = true := by decide +kernel
theorem E420CoreAt2291 : Lite.pack row 2291 8 = true := by decide +kernel
theorem E420CoreAt2299 : Lite.pack row 2299 8 = true := by decide +kernel
theorem E420CoreAt2307 : Lite.pack row 2307 8 = true := by decide +kernel
theorem E420CoreAt2315 : Lite.pack row 2315 8 = true := by decide +kernel
theorem E420CoreAt2323 : Lite.pack row 2323 8 = true := by decide +kernel
theorem E420CoreAt2331 : Lite.pack row 2331 8 = true := by decide +kernel
theorem E420CoreAt2339 : Lite.pack row 2339 8 = true := by decide +kernel
theorem E420CoreAt2347 : Lite.pack row 2347 8 = true := by decide +kernel
theorem E420CoreAt2355 : Lite.pack row 2355 8 = true := by decide +kernel
theorem E420CoreAt2363 : Lite.pack row 2363 8 = true := by decide +kernel
theorem E420CoreAt2371 : Lite.pack row 2371 8 = true := by decide +kernel
theorem E420CoreAt2379 : Lite.pack row 2379 8 = true := by decide +kernel
theorem E420CoreAt2387 : Lite.pack row 2387 8 = true := by decide +kernel
theorem E420CoreAt2395 : Lite.pack row 2395 8 = true := by decide +kernel
theorem E420CoreAt2403 : Lite.pack row 2403 8 = true := by decide +kernel
theorem E420CoreAt2411 : Lite.pack row 2411 8 = true := by decide +kernel
theorem E420CoreAt2419 : Lite.pack row 2419 8 = true := by decide +kernel
theorem E420CoreAt2427 : Lite.pack row 2427 8 = true := by decide +kernel
theorem E420CoreAt2435 : Lite.pack row 2435 8 = true := by decide +kernel
theorem E420CoreAt2443 : Lite.pack row 2443 8 = true := by decide +kernel
theorem E420CoreAt2451 : Lite.pack row 2451 4 = true := by decide +kernel

theorem E420Core : Lite.pack row 2035 420 = true :=
  (Ladder.pair (f:=row) (a:=2035) (b:=2243) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=2035) (b:=2139) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=2035) (b:=2083) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=2035) (b:=2059) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=2035) (b:=2043) (n:=8) (m:=16) rfl E420CoreAt2035 (Ladder.pair (f:=row) (a:=2043) (b:=2051) (n:=8) (m:=8) rfl E420CoreAt2043 E420CoreAt2051)) (Ladder.pair (f:=row) (a:=2059) (b:=2067) (n:=8) (m:=16) rfl E420CoreAt2059 (Ladder.pair (f:=row) (a:=2067) (b:=2075) (n:=8) (m:=8) rfl E420CoreAt2067 E420CoreAt2075))) (Ladder.pair (f:=row) (a:=2083) (b:=2107) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2083) (b:=2091) (n:=8) (m:=16) rfl E420CoreAt2083 (Ladder.pair (f:=row) (a:=2091) (b:=2099) (n:=8) (m:=8) rfl E420CoreAt2091 E420CoreAt2099)) (Ladder.pair (f:=row) (a:=2107) (b:=2123) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2107) (b:=2115) (n:=8) (m:=8) rfl E420CoreAt2107 E420CoreAt2115) (Ladder.pair (f:=row) (a:=2123) (b:=2131) (n:=8) (m:=8) rfl E420CoreAt2123 E420CoreAt2131)))) (Ladder.pair (f:=row) (a:=2139) (b:=2187) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=2139) (b:=2163) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=2139) (b:=2147) (n:=8) (m:=16) rfl E420CoreAt2139 (Ladder.pair (f:=row) (a:=2147) (b:=2155) (n:=8) (m:=8) rfl E420CoreAt2147 E420CoreAt2155)) (Ladder.pair (f:=row) (a:=2163) (b:=2171) (n:=8) (m:=16) rfl E420CoreAt2163 (Ladder.pair (f:=row) (a:=2171) (b:=2179) (n:=8) (m:=8) rfl E420CoreAt2171 E420CoreAt2179))) (Ladder.pair (f:=row) (a:=2187) (b:=2211) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2187) (b:=2195) (n:=8) (m:=16) rfl E420CoreAt2187 (Ladder.pair (f:=row) (a:=2195) (b:=2203) (n:=8) (m:=8) rfl E420CoreAt2195 E420CoreAt2203)) (Ladder.pair (f:=row) (a:=2211) (b:=2227) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2211) (b:=2219) (n:=8) (m:=8) rfl E420CoreAt2211 E420CoreAt2219) (Ladder.pair (f:=row) (a:=2227) (b:=2235) (n:=8) (m:=8) rfl E420CoreAt2227 E420CoreAt2235))))) (Ladder.pair (f:=row) (a:=2243) (b:=2347) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=2243) (b:=2291) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=2243) (b:=2267) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=2243) (b:=2251) (n:=8) (m:=16) rfl E420CoreAt2243 (Ladder.pair (f:=row) (a:=2251) (b:=2259) (n:=8) (m:=8) rfl E420CoreAt2251 E420CoreAt2259)) (Ladder.pair (f:=row) (a:=2267) (b:=2275) (n:=8) (m:=16) rfl E420CoreAt2267 (Ladder.pair (f:=row) (a:=2275) (b:=2283) (n:=8) (m:=8) rfl E420CoreAt2275 E420CoreAt2283))) (Ladder.pair (f:=row) (a:=2291) (b:=2315) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2291) (b:=2299) (n:=8) (m:=16) rfl E420CoreAt2291 (Ladder.pair (f:=row) (a:=2299) (b:=2307) (n:=8) (m:=8) rfl E420CoreAt2299 E420CoreAt2307)) (Ladder.pair (f:=row) (a:=2315) (b:=2331) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2315) (b:=2323) (n:=8) (m:=8) rfl E420CoreAt2315 E420CoreAt2323) (Ladder.pair (f:=row) (a:=2331) (b:=2339) (n:=8) (m:=8) rfl E420CoreAt2331 E420CoreAt2339)))) (Ladder.pair (f:=row) (a:=2347) (b:=2403) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=2347) (b:=2371) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2347) (b:=2355) (n:=8) (m:=16) rfl E420CoreAt2347 (Ladder.pair (f:=row) (a:=2355) (b:=2363) (n:=8) (m:=8) rfl E420CoreAt2355 E420CoreAt2363)) (Ladder.pair (f:=row) (a:=2371) (b:=2387) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2371) (b:=2379) (n:=8) (m:=8) rfl E420CoreAt2371 E420CoreAt2379) (Ladder.pair (f:=row) (a:=2387) (b:=2395) (n:=8) (m:=8) rfl E420CoreAt2387 E420CoreAt2395))) (Ladder.pair (f:=row) (a:=2403) (b:=2427) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=2403) (b:=2411) (n:=8) (m:=16) rfl E420CoreAt2403 (Ladder.pair (f:=row) (a:=2411) (b:=2419) (n:=8) (m:=8) rfl E420CoreAt2411 E420CoreAt2419)) (Ladder.pair (f:=row) (a:=2427) (b:=2443) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=2427) (b:=2435) (n:=8) (m:=8) rfl E420CoreAt2427 E420CoreAt2435) (Ladder.pair (f:=row) (a:=2443) (b:=2451) (n:=8) (m:=4) rfl E420CoreAt2443 E420CoreAt2451))))))

#print axioms E420Core
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
