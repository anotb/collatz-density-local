module
public import D37DeltaIceHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Harvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E420CoreAt2021 : Lite.pack row 2021 8 = true := by decide +kernel
theorem E420CoreAt2029 : Lite.pack row 2029 8 = true := by decide +kernel
theorem E420CoreAt2037 : Lite.pack row 2037 8 = true := by decide +kernel
theorem E420CoreAt2045 : Lite.pack row 2045 8 = true := by decide +kernel
theorem E420CoreAt2053 : Lite.pack row 2053 8 = true := by decide +kernel
theorem E420CoreAt2061 : Lite.pack row 2061 8 = true := by decide +kernel
theorem E420CoreAt2069 : Lite.pack row 2069 8 = true := by decide +kernel
theorem E420CoreAt2077 : Lite.pack row 2077 8 = true := by decide +kernel
theorem E420CoreAt2085 : Lite.pack row 2085 8 = true := by decide +kernel
theorem E420CoreAt2093 : Lite.pack row 2093 8 = true := by decide +kernel
theorem E420CoreAt2101 : Lite.pack row 2101 8 = true := by decide +kernel
theorem E420CoreAt2109 : Lite.pack row 2109 8 = true := by decide +kernel
theorem E420CoreAt2117 : Lite.pack row 2117 8 = true := by decide +kernel
theorem E420CoreAt2125 : Lite.pack row 2125 8 = true := by decide +kernel
theorem E420CoreAt2133 : Lite.pack row 2133 8 = true := by decide +kernel
theorem E420CoreAt2141 : Lite.pack row 2141 8 = true := by decide +kernel
theorem E420CoreAt2149 : Lite.pack row 2149 8 = true := by decide +kernel
theorem E420CoreAt2157 : Lite.pack row 2157 8 = true := by decide +kernel
theorem E420CoreAt2165 : Lite.pack row 2165 8 = true := by decide +kernel
theorem E420CoreAt2173 : Lite.pack row 2173 8 = true := by decide +kernel
theorem E420CoreAt2181 : Lite.pack row 2181 8 = true := by decide +kernel
theorem E420CoreAt2189 : Lite.pack row 2189 8 = true := by decide +kernel
theorem E420CoreAt2197 : Lite.pack row 2197 8 = true := by decide +kernel
theorem E420CoreAt2205 : Lite.pack row 2205 8 = true := by decide +kernel
theorem E420CoreAt2213 : Lite.pack row 2213 8 = true := by decide +kernel
theorem E420CoreAt2221 : Lite.pack row 2221 8 = true := by decide +kernel
theorem E420CoreAt2229 : Lite.pack row 2229 8 = true := by decide +kernel
theorem E420CoreAt2237 : Lite.pack row 2237 8 = true := by decide +kernel
theorem E420CoreAt2245 : Lite.pack row 2245 8 = true := by decide +kernel
theorem E420CoreAt2253 : Lite.pack row 2253 8 = true := by decide +kernel
theorem E420CoreAt2261 : Lite.pack row 2261 8 = true := by decide +kernel
theorem E420CoreAt2269 : Lite.pack row 2269 8 = true := by decide +kernel
theorem E420CoreAt2277 : Lite.pack row 2277 8 = true := by decide +kernel
theorem E420CoreAt2285 : Lite.pack row 2285 8 = true := by decide +kernel
theorem E420CoreAt2293 : Lite.pack row 2293 8 = true := by decide +kernel
theorem E420CoreAt2301 : Lite.pack row 2301 8 = true := by decide +kernel
theorem E420CoreAt2309 : Lite.pack row 2309 8 = true := by decide +kernel
theorem E420CoreAt2317 : Lite.pack row 2317 8 = true := by decide +kernel
theorem E420CoreAt2325 : Lite.pack row 2325 8 = true := by decide +kernel
theorem E420CoreAt2333 : Lite.pack row 2333 8 = true := by decide +kernel
theorem E420CoreAt2341 : Lite.pack row 2341 8 = true := by decide +kernel
theorem E420CoreAt2349 : Lite.pack row 2349 8 = true := by decide +kernel
theorem E420CoreAt2357 : Lite.pack row 2357 8 = true := by decide +kernel
theorem E420CoreAt2365 : Lite.pack row 2365 8 = true := by decide +kernel
theorem E420CoreAt2373 : Lite.pack row 2373 8 = true := by decide +kernel
theorem E420CoreAt2381 : Lite.pack row 2381 8 = true := by decide +kernel
theorem E420CoreAt2389 : Lite.pack row 2389 8 = true := by decide +kernel
theorem E420CoreAt2397 : Lite.pack row 2397 8 = true := by decide +kernel
theorem E420CoreAt2405 : Lite.pack row 2405 8 = true := by decide +kernel
theorem E420CoreAt2413 : Lite.pack row 2413 8 = true := by decide +kernel
theorem E420CoreAt2421 : Lite.pack row 2421 8 = true := by decide +kernel
theorem E420CoreAt2429 : Lite.pack row 2429 8 = true := by decide +kernel
theorem E420CoreAt2437 : Lite.pack row 2437 4 = true := by decide +kernel

theorem E420Core : Lite.pack row 2021 420 = true :=
  (Ladder.pair (f:=row) (a:=2021) (b:=2229) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=2021) (b:=2125) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=2021) (b:=2069) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=2021) (b:=2045) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=2021) (b:=2029) (n:=8) (m:=16) rfl E420CoreAt2021 (Ladder.pair (f:=row) (a:=2029) (b:=2037) (n:=8) (m:=8) rfl E420CoreAt2029 E420CoreAt2037)) (Ladder.pair (f:=row) (a:=2045) (b:=2053) (n:=8) (m:=16) rfl E420CoreAt2045 (Ladder.pair (f:=row) (a:=2053) (b:=2061) (n:=8) (m:=8) rfl E420CoreAt2053 E420CoreAt2061))) (Ladder.pair (f:=row) (a:=2069) (b:=2093) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2069) (b:=2077) (n:=8) (m:=16) rfl E420CoreAt2069 (Ladder.pair (f:=row) (a:=2077) (b:=2085) (n:=8) (m:=8) rfl E420CoreAt2077 E420CoreAt2085)) (Ladder.pair (f:=row) (a:=2093) (b:=2109) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2093) (b:=2101) (n:=8) (m:=8) rfl E420CoreAt2093 E420CoreAt2101) (Ladder.pair (f:=row) (a:=2109) (b:=2117) (n:=8) (m:=8) rfl E420CoreAt2109 E420CoreAt2117)))) (Ladder.pair (f:=row) (a:=2125) (b:=2173) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=2125) (b:=2149) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=2125) (b:=2133) (n:=8) (m:=16) rfl E420CoreAt2125 (Ladder.pair (f:=row) (a:=2133) (b:=2141) (n:=8) (m:=8) rfl E420CoreAt2133 E420CoreAt2141)) (Ladder.pair (f:=row) (a:=2149) (b:=2157) (n:=8) (m:=16) rfl E420CoreAt2149 (Ladder.pair (f:=row) (a:=2157) (b:=2165) (n:=8) (m:=8) rfl E420CoreAt2157 E420CoreAt2165))) (Ladder.pair (f:=row) (a:=2173) (b:=2197) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2173) (b:=2181) (n:=8) (m:=16) rfl E420CoreAt2173 (Ladder.pair (f:=row) (a:=2181) (b:=2189) (n:=8) (m:=8) rfl E420CoreAt2181 E420CoreAt2189)) (Ladder.pair (f:=row) (a:=2197) (b:=2213) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2197) (b:=2205) (n:=8) (m:=8) rfl E420CoreAt2197 E420CoreAt2205) (Ladder.pair (f:=row) (a:=2213) (b:=2221) (n:=8) (m:=8) rfl E420CoreAt2213 E420CoreAt2221))))) (Ladder.pair (f:=row) (a:=2229) (b:=2333) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=2229) (b:=2277) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=2229) (b:=2253) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=2229) (b:=2237) (n:=8) (m:=16) rfl E420CoreAt2229 (Ladder.pair (f:=row) (a:=2237) (b:=2245) (n:=8) (m:=8) rfl E420CoreAt2237 E420CoreAt2245)) (Ladder.pair (f:=row) (a:=2253) (b:=2261) (n:=8) (m:=16) rfl E420CoreAt2253 (Ladder.pair (f:=row) (a:=2261) (b:=2269) (n:=8) (m:=8) rfl E420CoreAt2261 E420CoreAt2269))) (Ladder.pair (f:=row) (a:=2277) (b:=2301) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2277) (b:=2285) (n:=8) (m:=16) rfl E420CoreAt2277 (Ladder.pair (f:=row) (a:=2285) (b:=2293) (n:=8) (m:=8) rfl E420CoreAt2285 E420CoreAt2293)) (Ladder.pair (f:=row) (a:=2301) (b:=2317) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2301) (b:=2309) (n:=8) (m:=8) rfl E420CoreAt2301 E420CoreAt2309) (Ladder.pair (f:=row) (a:=2317) (b:=2325) (n:=8) (m:=8) rfl E420CoreAt2317 E420CoreAt2325)))) (Ladder.pair (f:=row) (a:=2333) (b:=2389) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=2333) (b:=2357) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=2333) (b:=2341) (n:=8) (m:=16) rfl E420CoreAt2333 (Ladder.pair (f:=row) (a:=2341) (b:=2349) (n:=8) (m:=8) rfl E420CoreAt2341 E420CoreAt2349)) (Ladder.pair (f:=row) (a:=2357) (b:=2373) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=2357) (b:=2365) (n:=8) (m:=8) rfl E420CoreAt2357 E420CoreAt2365) (Ladder.pair (f:=row) (a:=2373) (b:=2381) (n:=8) (m:=8) rfl E420CoreAt2373 E420CoreAt2381))) (Ladder.pair (f:=row) (a:=2389) (b:=2413) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=2389) (b:=2397) (n:=8) (m:=16) rfl E420CoreAt2389 (Ladder.pair (f:=row) (a:=2397) (b:=2405) (n:=8) (m:=8) rfl E420CoreAt2397 E420CoreAt2405)) (Ladder.pair (f:=row) (a:=2413) (b:=2429) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=2413) (b:=2421) (n:=8) (m:=8) rfl E420CoreAt2413 E420CoreAt2421) (Ladder.pair (f:=row) (a:=2429) (b:=2437) (n:=8) (m:=4) rfl E420CoreAt2429 E420CoreAt2437))))))

#print axioms E420Core
end CollatzLocal.Narrow.DensityRoute.Port.Harvest
end
