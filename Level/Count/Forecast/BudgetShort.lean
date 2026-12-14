module

public import Level.Count.Forecast.BudgetBound
public import Level.Count.Forecast.BudgetCubes

/-!
# Eight sweeps from 4,802 to 11,315 trits

The 114-mark opening and mixed steps supply a 398-bit deficit.
The eight sweeps add 114,022 halvings. All deficits use units of
1/65,536 bit. The inverse block estimates enter through SweepLaw.
-/

@[expose] public section
namespace CollatzLocal.Narrow

private theorem short_cube_193 : CubeGain 102 8 311 168 :=
  checked_cube (by decide +kernel)

private theorem short_cube_194 : CubeGain 103 8 279 149 :=
  checked_cube (by decide +kernel)

private theorem short_cube_197 : CubeGain 106 8 151 78 :=
  checked_cube (by decide +kernel)

private theorem short_cube_198 : CubeGain 107 8 182 93 :=
  checked_cube (by decide +kernel)

private theorem short_cube_199 : CubeGain 108 8 275 139 :=
  checked_cube (by decide +kernel)

private theorem short_cube_202 : CubeGain 111 8 143 70 :=
  checked_cube (by decide +kernel)

private theorem short_cube_203 : CubeGain 112 8 289 140 :=
  checked_cube (by decide +kernel)

private theorem short_cube_206 : CubeGain 115 8 315 148 :=
  checked_cube (by decide +kernel)

private theorem short_cube_207 : CubeGain 116 8 316 147 :=
  checked_cube (by decide +kernel)

private theorem short_cube_210 : CubeGain 119 8 166 75 :=
  checked_cube (by decide +kernel)

private theorem short_cube_212 : CubeGain 121 8 300 133 :=
  checked_cube (by decide +kernel)

private theorem short_cube_213 : CubeGain 122 8 255 112 :=
  checked_cube (by decide +kernel)

private theorem short_cube_214 : CubeGain 123 8 285 124 :=
  checked_cube (by decide +kernel)

private theorem short_cube_216 : CubeGain 125 8 295 126 :=
  checked_cube (by decide +kernel)

private theorem short_cube_219 : CubeGain 128 8 255 106 :=
  checked_cube (by decide +kernel)

private theorem short_cube_220 : CubeGain 129 8 216 89 :=
  checked_cube (by decide +kernel)

private theorem short_cube_223 : CubeGain 132 8 269 108 :=
  checked_cube (by decide +kernel)

private theorem short_cube_224 : CubeGain 133 8 314 125 :=
  checked_cube (by decide +kernel)

private theorem short_cube_226 : CubeGain 135 8 235 92 :=
  checked_cube (by decide +kernel)

private theorem short_cube_228 : CubeGain 137 8 335 129 :=
  checked_cube (by decide +kernel)

private theorem short_cube_231 : CubeGain 140 8 165 62 :=
  checked_cube (by decide +kernel)

private theorem short_cube_232 : CubeGain 141 8 279 104 :=
  checked_cube (by decide +kernel)

private theorem short_cube_236 : CubeGain 145 8 191 69 :=
  checked_cube (by decide +kernel)

private theorem short_cube_239 : CubeGain 148 8 303 107 :=
  checked_cube (by decide +kernel)

private theorem short_cube_242 : CubeGain 151 8 249 86 :=
  checked_cube (by decide +kernel)

private theorem short_cube_245 : CubeGain 154 8 74 25 :=
  checked_cube (by decide +kernel)

private theorem short_cube_248 : CubeGain 157 8 251 83 :=
  checked_cube (by decide +kernel)

private theorem short_cube_252 : CubeGain 161 8 199 64 :=
  checked_cube (by decide +kernel)

private theorem short_cube_260 : CubeGain 169 8 82 25 :=
  checked_cube (by decide +kernel)

private theorem short_cube_268 : CubeGain 177 8 314 91 :=
  checked_cube (by decide +kernel)

private theorem short_cube_276 : CubeGain 185 8 344 95 :=
  checked_cube (by decide +kernel)

private theorem short_sweep_1 : Lower 5296 38 8 10567 26083328 0 4905450 := by
  have h8 : Lower 5296 38 8 10567 26083328 8 2700358 :=
    lower_last (D := 276) short_cube_276 (by decide +kernel)
  have h7 : Lower 5296 38 8 10567 26083328 7 3252080 :=
    lower_switch (D := 276) short_cube_276 h8 (by decide +kernel)
  have h6 : Lower 5296 38 8 10567 26083328 6 3658070 :=
    lower_switch (D := 268) short_cube_268 h7 (by decide +kernel)
  have h5 : Lower 5296 38 8 10567 26083328 5 3969955 :=
    lower_switch (D := 260) short_cube_260 h6 (by decide +kernel)
  have h4 : Lower 5296 38 8 10567 26083328 4 4221206 :=
    lower_switch (D := 252) short_cube_252 h5 (by decide +kernel)
  have h3 : Lower 5296 38 8 10567 26083328 3 4429017 :=
    lower_switch (D := 245) short_cube_245 h4 (by decide +kernel)
  have h2 : Lower 5296 38 8 10567 26083328 2 4604013 :=
    lower_switch (D := 239) short_cube_239 h3 (by decide +kernel)
  have h1 : Lower 5296 38 8 10567 26083328 1 4762262 :=
    lower_switch (D := 232) short_cube_232 h2 (by decide +kernel)
  have h0 : Lower 5296 38 8 10567 26083328 0 4905450 :=
    lower_switch (D := 226) short_cube_226 h1 (by decide +kernel)
  exact h0

private theorem short_sweep_2 : Lower 5868 44 7 11185 30988778 0 6063793 := by
  have h7 : Lower 5868 44 7 11185 30988778 7 3887283 :=
    lower_last (D := 248) short_cube_248 (by decide +kernel)
  have h6 : Lower 5868 44 7 11185 30988778 6 4455598 :=
    lower_switch (D := 248) short_cube_248 h7 (by decide +kernel)
  have h5 : Lower 5868 44 7 11185 30988778 5 4884668 :=
    lower_switch (D := 242) short_cube_242 h6 (by decide +kernel)
  have h4 : Lower 5868 44 7 11185 30988778 4 5219394 :=
    lower_switch (D := 236) short_cube_236 h5 (by decide +kernel)
  have h3 : Lower 5868 44 7 11185 30988778 3 5485316 :=
    lower_switch (D := 231) short_cube_231 h4 (by decide +kernel)
  have h2 : Lower 5868 44 7 11185 30988778 2 5710116 :=
    lower_switch (D := 225) cubeD225 h3 (by decide +kernel)
  have h1 : Lower 5868 44 7 11185 30988778 1 5901270 :=
    lower_switch (D := 220) short_cube_220 h2 (by decide +kernel)
  have h0 : Lower 5868 44 7 11185 30988778 0 6063793 :=
    lower_switch (D := 216) short_cube_216 h1 (by decide +kernel)
  exact h0

private theorem short_sweep_3 : Lower 6531 51 7 12217 37052571 0 7568560 := by
  have h7 : Lower 6531 51 7 12217 37052571 7 5314108 :=
    lower_last (D := 232) short_cube_232 (by decide +kernel)
  have h6 : Lower 6531 51 7 12217 37052571 6 5892028 :=
    lower_switch (D := 232) short_cube_232 h7 (by decide +kernel)
  have h5 : Lower 6531 51 7 12217 37052571 5 6330030 :=
    lower_switch (D := 228) short_cube_228 h6 (by decide +kernel)
  have h4 : Lower 6531 51 7 12217 37052571 4 6677161 :=
    lower_switch (D := 223) short_cube_223 h5 (by decide +kernel)
  have h3 : Lower 6531 51 7 12217 37052571 3 6954780 :=
    lower_switch (D := 219) short_cube_219 h4 (by decide +kernel)
  have h2 : Lower 6531 51 7 12217 37052571 2 7191723 :=
    lower_switch (D := 214) short_cube_214 h3 (by decide +kernel)
  have h1 : Lower 6531 51 7 12217 37052571 1 7392767 :=
    lower_switch (D := 210) short_cube_210 h2 (by decide +kernel)
  have h0 : Lower 6531 51 7 12217 37052571 0 7568560 :=
    lower_switch (D := 206) short_cube_206 h1 (by decide +kernel)
  exact h0

private theorem short_sweep_4 : Lower 7272 57 7 13409 44621131 0 9219671 := by
  have h7 : Lower 7272 57 7 13409 44621131 7 6910278 :=
    lower_last (D := 228) short_cube_228 (by decide +kernel)
  have h6 : Lower 7272 57 7 13409 44621131 6 7490621 :=
    lower_switch (D := 228) short_cube_228 h7 (by decide +kernel)
  have h5 : Lower 7272 57 7 13409 44621131 5 7937912 :=
    lower_switch (D := 224) short_cube_224 h6 (by decide +kernel)
  have h4 : Lower 7272 57 7 13409 44621131 4 8292639 :=
    lower_switch (D := 220) short_cube_220 h5 (by decide +kernel)
  have h3 : Lower 7272 57 7 13409 44621131 3 8583357 :=
    lower_switch (D := 216) short_cube_216 h4 (by decide +kernel)
  have h2 : Lower 7272 57 7 13409 44621131 2 8829369 :=
    lower_switch (D := 212) short_cube_212 h3 (by decide +kernel)
  have h1 : Lower 7272 57 7 13409 44621131 1 9034376 :=
    lower_switch (D := 209) cubeD209 h2 (by decide +kernel)
  have h0 : Lower 7272 57 7 13409 44621131 0 9219671 :=
    lower_switch (D := 205) cubeD205 h1 (by decide +kernel)
  exact h0

private theorem short_sweep_5 : Lower 8104 64 6 14433 53840802 0 11216754 := by
  have h6 : Lower 8104 64 6 14433 53840802 6 9048320 :=
    lower_last (D := 219) short_cube_219 (by decide +kernel)
  have h5 : Lower 8104 64 6 14433 53840802 5 9633990 :=
    lower_switch (D := 219) short_cube_219 h6 (by decide +kernel)
  have h4 : Lower 8104 64 6 14433 53840802 4 10087591 :=
    lower_switch (D := 216) short_cube_216 h5 (by decide +kernel)
  have h3 : Lower 8104 64 6 14433 53840802 3 10447852 :=
    lower_switch (D := 213) short_cube_213 h4 (by decide +kernel)
  have h2 : Lower 8104 64 6 14433 53840802 2 10740831 :=
    lower_switch (D := 210) short_cube_210 h3 (by decide +kernel)
  have h1 : Lower 8104 64 6 14433 53840802 1 10996884 :=
    lower_switch (D := 206) short_cube_206 h2 (by decide +kernel)
  have h0 : Lower 8104 64 6 14433 53840802 0 11216754 :=
    lower_switch (D := 203) short_cube_203 h1 (by decide +kernel)
  exact h0

private theorem short_sweep_6 : Lower 9027 71 6 15901 65057556 0 13612834 := by
  have h6 : Lower 9027 71 6 15901 65057556 6 11412474 :=
    lower_last (D := 218) cubeD218 (by decide +kernel)
  have h5 : Lower 9027 71 6 15901 65057556 5 11998721 :=
    lower_switch (D := 218) cubeD218 h6 (by decide +kernel)
  have h4 : Lower 9027 71 6 15901 65057556 4 12460612 :=
    lower_switch (D := 215) cubeD215 h5 (by decide +kernel)
  have h3 : Lower 9027 71 6 15901 65057556 3 12834223 :=
    lower_switch (D := 212) short_cube_212 h4 (by decide +kernel)
  have h2 : Lower 9027 71 6 15901 65057556 2 13131333 :=
    lower_switch (D := 210) short_cube_210 h3 (by decide +kernel)
  have h1 : Lower 9027 71 6 15901 65057556 1 13386712 :=
    lower_switch (D := 207) short_cube_207 h2 (by decide +kernel)
  have h0 : Lower 9027 71 6 15901 65057556 0 13612834 :=
    lower_switch (D := 204) cubeD204 h1 (by decide +kernel)
  exact h0

private theorem short_sweep_7 : Lower 10093 82 5 17315 78670390 0 16899219 := by
  have h5 : Lower 10093 82 5 17315 78670390 5 14879839 :=
    lower_last (D := 206) short_cube_206 (by decide +kernel)
  have h4 : Lower 10093 82 5 17315 78670390 4 15473137 :=
    lower_switch (D := 206) short_cube_206 h5 (by decide +kernel)
  have h3 : Lower 10093 82 5 17315 78670390 3 15937814 :=
    lower_switch (D := 204) cubeD204 h4 (by decide +kernel)
  have h2 : Lower 10093 82 5 17315 78670390 2 16309909 :=
    lower_switch (D := 202) short_cube_202 h3 (by decide +kernel)
  have h1 : Lower 10093 82 5 17315 78670390 1 16631226 :=
    lower_switch (D := 199) short_cube_199 h2 (by decide +kernel)
  have h0 : Lower 10093 82 5 17315 78670390 0 16899219 :=
    lower_switch (D := 197) short_cube_197 h1 (by decide +kernel)
  exact h0

private theorem short_sweep_8 : Lower 11315 94 4 18995 95569609 0 20869653 := by
  have h4 : Lower 11315 94 4 18995 95569609 4 19098378 :=
    lower_last (D := 198) short_cube_198 (by decide +kernel)
  have h3 : Lower 11315 94 4 18995 95569609 3 19696288 :=
    lower_switch (D := 198) short_cube_198 h4 (by decide +kernel)
  have h2 : Lower 11315 94 4 18995 95569609 2 20173249 :=
    lower_switch (D := 196) cubeD196 h3 (by decide +kernel)
  have h1 : Lower 11315 94 4 18995 95569609 1 20562683 :=
    lower_switch (D := 194) short_cube_194 h2 (by decide +kernel)
  have h0 : Lower 11315 94 4 18995 95569609 0 20869653 :=
    lower_switch (D := 193) short_cube_193 h1 (by decide +kernel)
  exact h0

theorem terminal_short_at_cost {G : Finset ℕ} {C : ℕ} (hs : SweepLaw G)
    (h0 : Deficit G 2400 2402 C 26083328) :
    Deficit G 2400 8915 (C + 114022) 116439262 := by
  have h1 : Deficit G 2400 2896 (C + 10567) 30988778 := by
    exact sweep_step (b := 38) (p := 8) (T := 10567) (v := 4905450)
      hs long_polygon h0 short_sweep_1 (by decide)
  have h2 : Deficit G 2400 3468 (C + 21752) 37052571 := by
    rw [show C + 21752 = C + 10567 + 11185 by rw [Nat.add_assoc]]
    exact sweep_step (b := 44) (p := 7) (T := 11185) (v := 6063793)
      hs long_polygon h1 short_sweep_2 (by decide)
  have h3 : Deficit G 2400 4131 (C + 33969) 44621131 := by
    rw [show C + 33969 = C + 21752 + 12217 by rw [Nat.add_assoc]]
    exact sweep_step (b := 51) (p := 7) (T := 12217) (v := 7568560)
      hs long_polygon h2 short_sweep_3 (by decide)
  have h4 : Deficit G 2400 4872 (C + 47378) 53840802 := by
    rw [show C + 47378 = C + 33969 + 13409 by rw [Nat.add_assoc]]
    exact sweep_step (b := 57) (p := 7) (T := 13409) (v := 9219671)
      hs long_polygon h3 short_sweep_4 (by decide)
  have h5 : Deficit G 2400 5704 (C + 61811) 65057556 := by
    rw [show C + 61811 = C + 47378 + 14433 by rw [Nat.add_assoc]]
    exact sweep_step (b := 64) (p := 6) (T := 14433) (v := 11216754)
      hs long_polygon h4 short_sweep_5 (by decide)
  have h6 : Deficit G 2400 6627 (C + 77712) 78670390 := by
    rw [show C + 77712 = C + 61811 + 15901 by rw [Nat.add_assoc]]
    exact sweep_step (b := 71) (p := 6) (T := 15901) (v := 13612834)
      hs long_polygon h5 short_sweep_6 (by decide)
  have h7 : Deficit G 2400 7693 (C + 95027) 95569609 := by
    rw [show C + 95027 = C + 77712 + 17315 by rw [Nat.add_assoc]]
    exact sweep_step (b := 82) (p := 5) (T := 17315) (v := 16899219)
      hs long_polygon h6 short_sweep_7 (by decide)
  have h8 : Deficit G 2400 8915 (C + 114022) 116439262 := by
    rw [show C + 114022 = C + 95027 + 18995 by rw [Nat.add_assoc]]
    exact sweep_step (b := 94) (p := 4) (T := 18995) (v := 20869653)
      hs long_polygon h7 short_sweep_8 (by decide)
  exact h8

theorem terminal_short {G : Finset ℕ} (hs : SweepLaw G)
    (h0 : Deficit G 2400 2402 313304 26083328) :
    Deficit G 2400 8915 427326 116439262 :=
  terminal_short_at_cost hs h0

end CollatzLocal.Narrow
end
