module

public import Level.Count.Transform.RelaxFinish
public import Level.Count.Forecast.BudgetBound
public import Level.Count.Forecast.BudgetCubes
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A fractional moment for the principal tree

A branch of mass m with j odd steps available carries the lower estimate
m − (799/800)^j (256X)^(1/16) m^(17/16). Its two children together
carry at least as much. At an exhausted branch this is at most 1/(256X).
All terminal nodes remain in one cut, so that cost is paid at most X times.
The leaves at the first crossing all have digit two.
-/

@[expose] public section
namespace CollatzLocal.Narrow.FinishGain
open Real FourRoute Finset CollatzPosDens.Level.FixedTime

noncomputable def credit (X j : ℕ) (m : ℝ) : ℝ :=
  m - (799 / 800 : ℝ) ^ j * (256 * (X : ℝ)) ^ (1 / 16 : ℝ) * m ^ (17 / 16 : ℝ)

private theorem left_end : (1 / 220 : ℝ) ^ (17 / 16 : ℝ) ≤ 18 / (25 * 220) := by
  apply le_of_pow_le_pow_left₀ (n := 16) (by positivity) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 220),
    show (17 / 16 : ℝ) * ((16 : ℕ) : ℝ) = (17 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

private theorem contraction {q : ℝ} (hq : 1 / 220 ≤ q) (hu : q < 1) :
    799 / 800 * q ^ (17 / 16 : ℝ) + (1 - q) ^ (17 / 16 : ℝ) ≤ 799 / 800 := by
  let a := (1 - q) * 220 / 219
  have ha : 0 ≤ a := by unfold a; linarith only [hu]
  have hb : 0 ≤ 1 - a := by unfold a; linarith only [hq]
  have h := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 17 / 16)).2
    (show (1 / 220 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) ha hb (by ring)
  dsimp only at h
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show a * (1 / 220) + (1 - a) * 1 = q by unfold a; ring, Real.one_rpow] at h
  have h₁ := mul_le_mul_of_nonneg_left left_end ha
  have h₂ : (1 - q) ^ (17 / 16 : ℝ) ≤ 1 - q :=
    Real.rpow_le_self_of_le_one (by linarith only [hu]) (by linarith only [hq]) (by norm_num)
  unfold a at h h₁
  linarith only [h, h₁, h₂, hu]

variable {X j D : ℕ} {m B : ℝ} {U V : Finset ℕ}

theorem split_credit {q : ℝ} (hm : 0 < m) (hq : 1 / 220 ≤ q) (hu : q < 1) :
    credit X (j + 1) m ≤ credit X (j + 1) (m * q) + credit X j (m * (1 - q)) := by
  have hq₀ : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have h := mul_le_mul_of_nonneg_left (contraction hq hu)
    (show 0 ≤ (799 / 800 : ℝ) ^ j * (256 * (X : ℝ)) ^ (1 / 16 : ℝ) *
      m ^ (17 / 16 : ℝ) by positivity)
  rw [credit, credit, credit, pow_succ, Real.mul_rpow hm.le hq₀.le,
    Real.mul_rpow hm.le (sub_nonneg.mpr hu.le)]
  linarith only [h]

private theorem exhausted (hx : 0 < X) (hm : 0 < m) :
    credit X 0 m ≤ 1 / (256 * (X : ℝ)) := by
  rw [credit, pow_zero, one_mul]
  rcases le_or_gt m (1 / (256 * (X : ℝ))) with h | h
  · exact (sub_le_self _ (by positivity)).trans h
  rw [div_lt_iff₀ (by positivity), mul_comm] at h
  have hs := Real.one_le_rpow h.le (by norm_num : (0 : ℝ) ≤ 1 / 16)
  rw [Real.mul_rpow (by positivity) hm.le] at hs
  rw [show (17 / 16 : ℝ) = 1 / 16 + 1 by norm_num, Real.rpow_add hm, Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_right hs hm.le,
    show 0 ≤ 1 / (256 * (X : ℝ)) by positivity]

private theorem initial (hx : 0 < X) (hl : log X ≤ 12432) :
    255 / 256 ≤ credit X 627690 1 := by
  have hr : (799 / 800 : ℝ) ^ (627690 : ℕ) * (256 * (X : ℝ)) ^ (1 / 16 : ℝ)
      ≤ 1 / 256 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity),
      log_mul (by positivity) (by positivity), one_div (256 : ℝ), log_inv,
      show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, log_pow]
    push_cast
    linarith only [hl, log_two_lt_d9,
      log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 799 / 800)]
  rw [credit, Real.one_rpow, mul_one]
  exact (by norm_num : (255 / 256 : ℝ) ≤ 1 - 1 / 256).trans (sub_le_sub_left hr 1)

noncomputable def paid (X : ℕ) (B : ℝ) (U : Finset ℕ) : ℝ :=
  (U.card : ℝ) / (256 * X) + B * (crossed X U).card

private theorem paid_union (hd : Disjoint U V) :
    paid X B (U ∪ V) = paid X B U + paid X B V := by
  have h : Disjoint (crossed X U) (crossed X V) := hd.mono (filter_subset _ _) (filter_subset _ _)
  have he : crossed X (U ∪ V) = crossed X U ∪ crossed X V := by simp [crossed, filter_union]
  rw [paid, paid, paid, he, card_union_of_disjoint hd, card_union_of_disjoint h,
    Nat.cast_add, Nat.cast_add, add_div]
  ring

private theorem stop {x : ℕ} (hx : 0 < X) (hm : 0 < m)
    (hb : X ≤ 4 * x → m ≤ B) (ht : j = 0 ∨ X ≤ 4 * x) :
    credit X j m ≤ paid X B {x} := by
  by_cases h : X ≤ 4 * x
  · simp only [paid, crossed, filter_singleton, ite_eq_left h, card_singleton,
      Nat.cast_one, mul_one]
    unfold credit
    exact (sub_le_self _ (by positivity)).trans ((hb h).trans
      (le_add_of_nonneg_left (by positivity)))
  simpa [paid, crossed, filter_singleton, h, ht.resolve_right h] using exhausted hx hm

private theorem build {w : ℕ → ℝ} (c : Capacity X w B) (l : ℕ) :
    ∀ x j E : ℕ, ∀ m : ℝ, x < X → x % 3 = 2 → j ≤ D → Trace 5 x (D - j) E →
      0 < m → m ≤ w x → j * X + (X - x) ≤ l →
      ∃ U, Cut X D x U ∧ (∀ u ∈ U, u % 3 = 2) ∧ credit X j m ≤ paid X B U := by
  induction l with
  | zero =>
    intro x j E m hx _ _ _ _ _ hlen
    omega
  | succ l ih =>
    intro x j E m hx hu hj tr hm hc hlen
    by_cases ht : j = 0 ∨ X ≤ 4 * x
    · exact ⟨{x}, Cut.single hx hu (Nat.sub_le _ _) tr, by simpa using hu,
        stop (by omega) hm (fun h => hc.trans (c.crossing x hu h)) ht⟩
    have hs : 4 * x < X := by omega
    have hp : Trace 5 (4 * x) (D - j) (E + 2) := tr.doubles 2
    have pr (p : ℝ) (h : 0 < p) (hu' : p ≤ w (4 * x)) :=
      ih (4 * x) j (E + 2) p hs (by omega) hj hp h hu' (by omega)
    rcases c.step x hu hs with h | ⟨y, q, s, hq, hq', hp', hy'⟩
    · obtain ⟨A, hA, ha, hb⟩ := pr m hm (hc.trans h)
      exact ⟨A, hA.up (principal_leads x), ha, hb⟩
    have hq₀ : 0 < q := by linarith only [hq]
    have hr₀ : 0 < 1 - q := sub_pos.mpr hq'
    obtain ⟨A, hA, huA, ha⟩ := pr _ (mul_pos hm hq₀)
      ((mul_le_mul_of_nonneg_right hc hq₀.le).trans hp')
    obtain ⟨e, hy⟩ := s.trace
    have hytr : Trace 5 y (D - (j - 1)) (E + e) := by
      rw [show D - (j - 1) = D - j + 1 by omega]
      exact tr.trans hy
    have shorter : (j - 1) * X + (X - y) ≤ l := by
      have hj' : j = j - 1 + 1 := by omega
      have hmul : j * X = (j - 1) * X + X := by
        conv_lhs => rw [hj']
        rw [Nat.succ_mul]
      omega
    obtain ⟨V, hV, huV, hv⟩ := ih y (j - 1) (E + e) (m * (1 - q)) (s.lt hs) s.1 (by omega)
      hytr (mul_pos hm hr₀) ((mul_le_mul_of_nonneg_right hc hr₀.le).trans hy') shorter
    obtain ⟨hd, hcut⟩ := hA.join hV s ⟨E, trace_leads tr⟩
    have split := split_credit (X := X) (j := j - 1) hm hq hq'
    rw [show j - 1 + 1 = j by omega] at split
    exact ⟨A ∪ V, hcut, fun u hu => (mem_union.mp hu).elim (huA u) (huV u),
      (split.trans (add_le_add ha hv)).trans_eq (paid_union hd).symm⟩

theorem cut {w : ℕ → ℝ} (c : Capacity X w B) (hx : 5 < X) (hl : log X ≤ 12432) :
    ∃ A : Finset ℕ, (∀ x ∈ A, x < X ∧ X ≤ 4 * x ∧ x % 3 = 2 ∧
      ∃ j ≤ 627690, ∃ e, Trace 5 x j e) ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ z i j, tmap^[i] z = x → tmap^[j] z = y → x = y) ∧
      254 / 256 ≤ B * (A.card : ℝ) := by
  have h : Trace 5 5 (627690 - 627690) 0 := by rw [Nat.sub_self]; exact Trace.refl (by decide)
  obtain ⟨U, hu, hu', hb⟩ := build (D := 627690) c (627690 * X + (X - 5)) 5 627690 0 1 hx
    (by decide) le_rfl h (by norm_num) c.root le_rfl
  have sub : crossed X U ⊆ U := filter_subset _ _
  refine ⟨crossed X U, ?_, ?_, ?_⟩
  · intro x hh
    exact ⟨hu.below x (sub hh), (mem_filter.mp hh).2, hu' x (sub hh), (hu.paths x (sub hh)).2⟩
  · intro x h₁ y h₂ z i j hi hj
    exact hu.apart x (sub h₁) y (sub h₂) z ⟨i, hi⟩ ⟨j, hj⟩
  · have hX : 0 < X := by omega
    have hcard : (U.card : ℝ) ≤ X := by
      exact_mod_cast (card_le_card (show U ⊆ range X from
        fun u h => mem_range.mpr (hu.below u h))).trans_eq (card_range X)
    have herr : (U.card : ℝ) / (256 * X) ≤ 1 / 256 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hcard]
    rw [paid] at hb
    linarith only [initial hX hl, hb, herr]

end CollatzLocal.Narrow.FinishGain
end

/-!
# Eight terminal sweeps after the 398-bit comparison

Each width is checked on the full binomial polygon. The selected
options use 113,588 halvings for 6,513 additional odd inversions.
-/

@[expose] public section
namespace CollatzLocal.Narrow.FinishGain

private theorem gain193 : CubeGain 102 8 311 168 :=
  checked_cube (by decide +kernel)

private theorem gain194 : CubeGain 103 8 279 149 :=
  checked_cube (by decide +kernel)

private theorem gain197 : CubeGain 106 8 151 78 :=
  checked_cube (by decide +kernel)

private theorem gain198 : CubeGain 107 8 182 93 :=
  checked_cube (by decide +kernel)

private theorem gain199 : CubeGain 108 8 275 139 :=
  checked_cube (by decide +kernel)

private theorem gain202 : CubeGain 111 8 143 70 :=
  checked_cube (by decide +kernel)

private theorem gain203 : CubeGain 112 8 289 140 :=
  checked_cube (by decide +kernel)

private theorem gain206 : CubeGain 115 8 315 148 :=
  checked_cube (by decide +kernel)

private theorem gain207 : CubeGain 116 8 316 147 :=
  checked_cube (by decide +kernel)

private theorem gain210 : CubeGain 119 8 166 75 :=
  checked_cube (by decide +kernel)

private theorem gain211 : CubeGain 120 8 181 81 :=
  checked_cube (by decide +kernel)

private theorem gain212 : CubeGain 121 8 300 133 :=
  checked_cube (by decide +kernel)

private theorem gain213 : CubeGain 122 8 255 112 :=
  checked_cube (by decide +kernel)

private theorem gain216 : CubeGain 125 8 295 126 :=
  checked_cube (by decide +kernel)

private theorem gain219 : CubeGain 128 8 255 106 :=
  checked_cube (by decide +kernel)

private theorem gain220 : CubeGain 129 8 216 89 :=
  checked_cube (by decide +kernel)

private theorem gain222 : CubeGain 131 8 284 115 :=
  checked_cube (by decide +kernel)

private theorem gain224 : CubeGain 133 8 314 125 :=
  checked_cube (by decide +kernel)

private theorem gain226 : CubeGain 135 8 235 92 :=
  checked_cube (by decide +kernel)

private theorem gain227 : CubeGain 136 8 273 106 :=
  checked_cube (by decide +kernel)

private theorem gain228 : CubeGain 137 8 335 129 :=
  checked_cube (by decide +kernel)

private theorem gain232 : CubeGain 141 8 279 104 :=
  checked_cube (by decide +kernel)

private theorem gain233 : CubeGain 142 8 265 98 :=
  checked_cube (by decide +kernel)

private theorem gain238 : CubeGain 147 8 267 95 :=
  checked_cube (by decide +kernel)

private theorem gain239 : CubeGain 148 8 303 107 :=
  checked_cube (by decide +kernel)

private theorem gain244 : CubeGain 153 8 191 65 :=
  checked_cube (by decide +kernel)

private theorem gain245 : CubeGain 154 8 74 25 :=
  checked_cube (by decide +kernel)

private theorem gain250 : CubeGain 159 8 46 15 :=
  checked_cube (by decide +kernel)

private theorem gain252 : CubeGain 161 8 199 64 :=
  checked_cube (by decide +kernel)

private theorem gain256 : CubeGain 165 8 214 67 :=
  checked_cube (by decide +kernel)

private theorem phase1 : Lower 5335 41 8 10603 26083328 0 5194141 := by
  have h8 : Lower 5335 41 8 10603 26083328 8 2930159 :=
    lower_last (D := 252) gain252 (by decide +kernel)
  have h7 : Lower 5335 41 8 10603 26083328 7 3496083 :=
    lower_switch (D := 252) gain252 h8 (by decide +kernel)
  have h6 : Lower 5335 41 8 10603 26083328 6 3919590 :=
    lower_switch (D := 245) gain245 h7 (by decide +kernel)
  have h5 : Lower 5335 41 8 10603 26083328 5 4243853 :=
    lower_switch (D := 239) gain239 h6 (by decide +kernel)
  have h4 : Lower 5335 41 8 10603 26083328 4 4505773 :=
    lower_switch (D := 232) gain232 h5 (by decide +kernel)
  have h3 : Lower 5335 41 8 10603 26083328 3 4721649 :=
    lower_switch (D := 226) gain226 h4 (by decide +kernel)
  have h2 : Lower 5335 41 8 10603 26083328 2 4901093 :=
    lower_switch (D := 221) cubeD221 h3 (by decide +kernel)
  have h1 : Lower 5335 41 8 10603 26083328 1 5056047 :=
    lower_switch (D := 216) gain216 h2 (by decide +kernel)
  exact lower_switch (D := 211) gain211 h1 (by decide +kernel)

private theorem phase2 : Lower 5894 43 7 11225 31277469 0 5984849 := by
  have h7 : Lower 5894 43 7 11225 31277469 7 3833389 :=
    lower_last (D := 256) gain256 (by decide +kernel)
  have h6 : Lower 5894 43 7 11225 31277469 6 4396957 :=
    lower_switch (D := 256) gain256 h7 (by decide +kernel)
  have h5 : Lower 5894 43 7 11225 31277469 5 4818545 :=
    lower_switch (D := 250) gain250 h6 (by decide +kernel)
  have h4 : Lower 5894 43 7 11225 31277469 4 5145695 :=
    lower_switch (D := 244) gain244 h5 (by decide +kernel)
  have h3 : Lower 5894 43 7 11225 31277469 3 5409681 :=
    lower_switch (D := 238) gain238 h4 (by decide +kernel)
  have h2 : Lower 5894 43 7 11225 31277469 2 5631530 :=
    lower_switch (D := 232) gain232 h3 (by decide +kernel)
  have h1 : Lower 5894 43 7 11225 31277469 1 5819851 :=
    lower_switch (D := 227) gain227 h2 (by decide +kernel)
  exact lower_switch (D := 222) gain222 h1 (by decide +kernel)

private theorem phase3 : Lower 6544 50 7 12243 37262318 0 7483685 := by
  have h7 : Lower 6544 50 7 12243 37262318 7 5241619 :=
    lower_last (D := 238) gain238 (by decide +kernel)
  have h6 : Lower 6544 50 7 12243 37262318 6 5815946 :=
    lower_switch (D := 238) gain238 h7 (by decide +kernel)
  have h5 : Lower 6544 50 7 12243 37262318 5 6254813 :=
    lower_switch (D := 233) gain233 h6 (by decide +kernel)
  have h4 : Lower 6544 50 7 12243 37262318 4 6601455 :=
    lower_switch (D := 228) gain228 h5 (by decide +kernel)
  have h3 : Lower 6544 50 7 12243 37262318 3 6877306 :=
    lower_switch (D := 224) gain224 h4 (by decide +kernel)
  have h2 : Lower 6544 50 7 12243 37262318 2 7111319 :=
    lower_switch (D := 219) gain219 h3 (by decide +kernel)
  have h1 : Lower 6544 50 7 12243 37262318 1 7309891 :=
    lower_switch (D := 215) cubeD215 h2 (by decide +kernel)
  exact lower_switch (D := 211) gain211 h1 (by decide +kernel)

private theorem phase4 : Lower 7272 56 6 13131 44746003 0 9054161 := by
  have h6 : Lower 7272 56 6 13131 44746003 6 6935322 :=
    lower_last (D := 228) gain228 (by decide +kernel)
  have h5 : Lower 7272 56 6 13131 44746003 5 7515665 :=
    lower_switch (D := 228) gain228 h6 (by decide +kernel)
  have h4 : Lower 7272 56 6 13131 44746003 4 7963058 :=
    lower_switch (D := 224) gain224 h5 (by decide +kernel)
  have h3 : Lower 7272 56 6 13131 44746003 3 8317960 :=
    lower_switch (D := 220) gain220 h4 (by decide +kernel)
  have h2 : Lower 7272 56 6 13131 44746003 2 8608909 :=
    lower_switch (D := 216) gain216 h3 (by decide +kernel)
  have h1 : Lower 7272 56 6 13131 44746003 1 8846535 :=
    lower_switch (D := 213) gain213 h2 (by decide +kernel)
  exact lower_switch (D := 209) cubeD209 h1 (by decide +kernel)

private theorem phase5 : Lower 8104 64 6 14433 53800164 0 11208051 := by
  have h6 : Lower 8104 64 6 14433 53800164 6 9039901 :=
    lower_last (D := 219) gain219 (by decide +kernel)
  have h5 : Lower 8104 64 6 14433 53800164 5 9625571 :=
    lower_switch (D := 219) gain219 h6 (by decide +kernel)
  have h4 : Lower 8104 64 6 14433 53800164 4 10079146 :=
    lower_switch (D := 216) gain216 h5 (by decide +kernel)
  have h3 : Lower 8104 64 6 14433 53800164 3 10439362 :=
    lower_switch (D := 213) gain213 h4 (by decide +kernel)
  have h2 : Lower 8104 64 6 14433 53800164 2 10732284 :=
    lower_switch (D := 210) gain210 h3 (by decide +kernel)
  have h1 : Lower 8104 64 6 14433 53800164 1 10988262 :=
    lower_switch (D := 206) gain206 h2 (by decide +kernel)
  exact lower_switch (D := 203) gain203 h1 (by decide +kernel)

private theorem phase6 : Lower 9027 71 5 15643 65008215 0 13508210 := by
  have h5 : Lower 9027 71 5 15643 65008215 5 11530147 :=
    lower_last (D := 215) cubeD215 (by decide +kernel)
  have h4 : Lower 9027 71 5 15643 65008215 4 12118205 :=
    lower_switch (D := 215) cubeD215 h5 (by decide +kernel)
  have h3 : Lower 9027 71 5 15643 65008215 3 12582480 :=
    lower_switch (D := 212) gain212 h4 (by decide +kernel)
  have h2 : Lower 9027 71 5 15643 65008215 2 12945126 :=
    lower_switch (D := 210) gain210 h3 (by decide +kernel)
  have h1 : Lower 9027 71 5 15643 65008215 1 13247828 :=
    lower_switch (D := 207) gain207 h2 (by decide +kernel)
  exact lower_switch (D := 204) cubeD204 h1 (by decide +kernel)

private theorem phase7 : Lower 10093 82 5 17315 78516425 0 16865222 := by
  have h5 : Lower 10093 82 5 17315 78516425 5 14846397 :=
    lower_last (D := 206) gain206 (by decide +kernel)
  have h4 : Lower 10093 82 5 17315 78516425 4 15439695 :=
    lower_switch (D := 206) gain206 h5 (by decide +kernel)
  have h3 : Lower 10093 82 5 17315 78516425 3 15904307 :=
    lower_switch (D := 204) cubeD204 h4 (by decide +kernel)
  have h2 : Lower 10093 82 5 17315 78516425 2 16276289 :=
    lower_switch (D := 202) gain202 h3 (by decide +kernel)
  have h1 : Lower 10093 82 5 17315 78516425 1 16597425 :=
    lower_switch (D := 199) gain199 h2 (by decide +kernel)
  exact lower_switch (D := 197) gain197 h1 (by decide +kernel)

private theorem phase8 : Lower 11315 94 4 18995 95381647 0 20827275 := by
  have h4 : Lower 11315 94 4 18995 95381647 4 19056346 :=
    lower_last (D := 198) gain198 (by decide +kernel)
  have h3 : Lower 11315 94 4 18995 95381647 3 19654256 :=
    lower_switch (D := 198) gain198 h4 (by decide +kernel)
  have h2 : Lower 11315 94 4 18995 95381647 2 20131141 :=
    lower_switch (D := 196) cubeD196 h3 (by decide +kernel)
  have h1 : Lower 11315 94 4 18995 95381647 1 20520442 :=
    lower_switch (D := 194) gain194 h2 (by decide +kernel)
  exact lower_switch (D := 193) gain193 h1 (by decide +kernel)

theorem terminal {G : Finset ℕ} (hs : SweepLaw G)
    (h0 : Deficit G 2400 2402 313304 26083328) :
    Deficit G 2400 8915 426892 116208922 := by
  have h1 : Deficit G 2400 2935 323907 31277469 :=
    sweep_step (b := 41) (p := 8) (T := 10603) (v := 5194141)
      hs long_polygon h0 phase1 (by decide)
  have h2 : Deficit G 2400 3494 335132 37262318 :=
    sweep_step (b := 43) (p := 7) (T := 11225) (v := 5984849)
      hs long_polygon h1 phase2 (by decide)
  have h3 : Deficit G 2400 4144 347375 44746003 :=
    sweep_step (b := 50) (p := 7) (T := 12243) (v := 7483685)
      hs long_polygon h2 phase3 (by decide)
  have h4 : Deficit G 2400 4872 360506 53800164 :=
    sweep_step (b := 56) (p := 6) (T := 13131) (v := 9054161)
      hs long_polygon h3 phase4 (by decide)
  have h5 : Deficit G 2400 5704 374939 65008215 :=
    sweep_step (b := 64) (p := 6) (T := 14433) (v := 11208051)
      hs long_polygon h4 phase5 (by decide)
  have h6 : Deficit G 2400 6627 390582 78516425 :=
    sweep_step (b := 71) (p := 5) (T := 15643) (v := 13508210)
      hs long_polygon h5 phase6 (by decide)
  have h7 : Deficit G 2400 7693 407897 95381647 :=
    sweep_step (b := 82) (p := 5) (T := 17315) (v := 16865222)
      hs long_polygon h6 phase7 (by decide)
  have h8 : Deficit G 2400 8915 426892 116208922 :=
    sweep_step (b := 94) (p := 4) (T := 18995) (v := 20827275)
      hs long_polygon h7 phase8 (by decide)
  exact h8

end CollatzLocal.Narrow.FinishGain
end

/-!
# The two deadlines at denominator 2^414806

The fractional moment leaves at least 254/256 of the mass available
at the crossing. Bounding (4 · 5)^0.9016 by 15 gives the factor 915.
The entire crossing has digit two, so a single deficit estimate suffices.

In units of 2^16156 there are at least 49/5 leaves, and at most 44/5
fail. The remaining paths pay for 16,156 bits of the final count.
-/

@[expose] public section
namespace CollatzLocal.Narrow.FinishGain
open Finset Real CollatzPosDens LiftReplay Five

set_option maxRecDepth 6144

variable {X : ℕ}

private theorem crossing {x : ℕ} (hx : 0 < x) (hX : 0 < X) (h : X ≤ 4 * x) :
    NewTree.scaleAt x ≤ 15 / exp (0.9016 * log X) := by
  have hh : (X : ℝ) ≤ 4 * x := by exact_mod_cast h
  have ht := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity)] at ht
  have hc : (20 : ℝ) ^ 1127 ≤ 15 ^ 1250 := by
    exact_mod_cast (show (20 : ℕ) ^ 1127 ≤ 15 ^ 1250 by decide +kernel)
  have hl := log_le_log (by positivity) hc
  rw [log_pow, log_pow, show (20 : ℝ) = 4 * 5 by norm_num,
    log_mul (by positivity) (by positivity)] at hl
  push_cast at hl
  rw [NewTree.scaleAt, le_div_iff₀ (exp_pos _), ← exp_add]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp]
  linarith only [ht, hl]

private theorem capacity {v : ℕ → ℕ} (c : NewTree.RowTable v) (hX : 0 < X) :
    Capacity X (NewTree.densityWeight v) (915 / exp (0.9016 * log X)) := by
  have h := c.cap hX
  refine ⟨h.root, ?_, h.step⟩
  intro x hd hx
  have hh : (NewTree.raw v x : ℝ) ≤ 61 * NewTree.raw v 5 := by exact_mod_cast c.bound x
  have hs := crossing (show 0 < x by omega) hX hx
  have hv : 0 < (NewTree.raw v 5 : ℝ) := Nat.cast_pos.mpr c.tip
  rw [NewTree.densityWeight, div_le_iff₀ hv]
  have he : 0 < NewTree.scaleAt x := exp_pos _
  refine (mul_le_mul hh hs he.le (by positivity)).trans_eq ?_
  ring

private theorem total (hx : X = 3 ^ 11315) :
    10 / 9 * (2 : ℝ) ^ 16169 ≤ exp (0.9016 * log X) := by
  have h := log_le_log (by positivity : (0 : ℝ) < (10 / 9) ^ 13)
    (by norm_num : (10 / 9 : ℝ) ^ 13 ≤ 2 ^ 2)
  rw [log_pow, log_pow] at h
  push_cast at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_exp, hx, Nat.cast_pow,
    Nat.cast_ofNat, log_pow]
  push_cast
  linarith only [h, log_two_lt_d9, log_three_gt_d9]

private theorem spend (hx : X = 3 ^ 11315) : log X ≤ 12432 := by
  rw [hx, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  push_cast
  linarith only [log_three_lt_d9]

private theorem ratio {a b c : ℝ} (ha : 0 < a)
    (ht : 10 / 9 * (a * 2 ^ 13) ≤ b) (hr : 254 / 256 * b ≤ 915 * c) :
    49 * a ≤ 5 * c := by
  linarith only [ha, ht, hr]

private theorem headcount {c : ℕ} (hx : X = 3 ^ 11315)
    (h : 254 / 256 ≤ 915 / exp (0.9016 * log X) * (c : ℝ)) :
    49 * 2 ^ 16156 ≤ 5 * c := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (exp_pos _)] at h
  have ht := total hx
  rw [show 16169 = 16156 + 13 by decide, pow_add] at ht
  have he := ratio (pow_pos (by norm_num : (0 : ℝ) < 2) 16156) ht h
  exact_mod_cast he

theorem leaves (h : NewTree.PrincipalTable) :
    ∃ A : Finset ℕ, 49 * 2 ^ 16156 ≤ 5 * A.card ∧
      (∀ x ∈ A, Leaf x ∧ x % 3 = 2) ∧ Separated A := by
  obtain ⟨v, hv⟩ := h
  have hx : 5 < 3 ^ 11315 := by decide +kernel
  obtain ⟨A, ha, hb, hc⟩ := cut (capacity hv (Nat.zero_lt_of_lt hx)) hx (spend rfl)
  refine ⟨A, headcount (c := A.card) rfl hc, ?_, hb⟩
  intro x h
  obtain ⟨hx, hy, hd, ht⟩ := ha x h
  exact ⟨⟨hx, hy, by omega, ht⟩, hd⟩

variable {F A : Finset ℕ} {q R C : ℕ}

open Classical in
theorem discard (hq : 0 < q) (h : ∀ x ∈ A, x < 3 ^ (q + R) ∧ x % 3 = 2) :
    A.card ≤ #{x ∈ A | Routed F q R C x} + bad F q R C 2 := by
  let G := {x ∈ A | Routed F q R C x}
  let D := {u ∈ range (3 ^ (q + R - 1)) | ¬ Routed F q R C (2 + 3 * u)}
  have hsub : A ⊆ G ∪ D.image (fun u => 2 + 3 * u) := by
    intro x hx
    by_cases hr : Routed F q R C x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hr⟩)
    obtain ⟨hb, hd⟩ := h x hx
    have he : x = 2 + 3 * (x / 3) := by omega
    have hp : 3 ^ (q + R) = 3 * 3 ^ (q + R - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q + R), pow_succ']
    rw [hp] at hb
    refine mem_union_right _ (mem_image.mpr
      ⟨x / 3, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, he.symm⟩)
    rwa [← he]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private theorem one_class {a b d e m l D : ℕ} (hd : 0 < d) (he : 0 < e)
    (heq : 65536 = d * e) (h : a ^ 65536 * 2 ^ D ≤ b ^ 65536)
    (ht : (5 * b) ^ d ≤ 44 ^ d * 2 ^ m) (hl : m * e ≤ l * 65536 + D) :
    5 * a ≤ 44 * 2 ^ l := by
  rw [heq] at h hl
  apply (Nat.pow_le_pow_iff_left (Nat.mul_pos hd he).ne').mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
  calc
    _ = 5 ^ (d * e) * (a ^ (d * e) * 2 ^ D) := by rw [mul_pow, mul_assoc]
    _ ≤ 5 ^ (d * e) * b ^ (d * e) := Nat.mul_le_mul_left _ h
    _ = ((5 * b) ^ d) ^ e := by rw [← mul_pow, pow_mul]
    _ ≤ (44 ^ d * 2 ^ m) ^ e := Nat.pow_le_pow_left ht _
    _ = 44 ^ (d * e) * 2 ^ (m * e) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 44 ^ (d * e) * 2 ^ (l * (d * e) + D) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl)
    _ = _ := by rw [mul_pow (44 : ℕ), ← pow_mul (2 : ℕ), mul_assoc, pow_add]

private theorem price :
    (5 * (3 : ℕ) ^ 11314) ^ 16 ≤ 44 ^ 16 * 2 ^ 286867 := by decide +kernel

private theorem class_limit {D L : ℕ} (h : Deficit F q R C D)
    (ht : q + R = 11315) (hl : 286867 * 4096 ≤ L * 65536 + D) :
    5 * bad F q R C 2 ≤ 44 * 2 ^ L := by
  have hh := h 2 (.inr rfl)
  rw [show q + R - 1 = 11314 by omega] at hh
  exact one_class (d := 16) (e := 4096) (m := 286867) (b := 3 ^ 11314)
    (by decide) (by decide) (by decide) hh price hl

private theorem survive {a b t u : ℕ} (ha : 49 * t ≤ 5 * a) (hu : 5 * u ≤ 44 * t)
    (hb : a ≤ b + u) : t ≤ b := by omega

open Classical in
theorem survivors (h : Deficit F 2400 8915 C 116208922)
    (ha : 49 * 2 ^ 16156 ≤ 5 * A.card) (hm : ∀ x ∈ A, Leaf x ∧ x % 3 = 2) :
    2 ^ 16156 ≤ #{x ∈ A | Routed F 2400 8915 C x} := by
  exact survive ha (class_limit h (by decide) (by decide))
    (discard (F := F) (R := 8915) (C := C) (by decide : 0 < 2400) fun x hx =>
      ⟨(hm x hx).1.1, (hm x hx).2⟩)

open Classical in
theorem short_count (htree : NewTree.PrincipalTable) (h : Deficit F 2400 2402 313304 26083328)
    (hf : ∀ y ∈ F, Offers y) (N : ℕ) :
    ⌊(1 / 2 ^ (414806 : ℕ) : ℚ) * N⌋₊ ≤ (Five.clockBand N).card := by
  have hr := terminal (sweepLaw F) h
  obtain ⟨A, ha, hm, hs⟩ := leaves htree
  let B := {x ∈ A | Routed F 2400 8915 426892 x}
  have sub : B ⊆ A := filter_subset _ _
  have many : 2 ^ 16156 ≤ B.card := survivors hr ha hm
  have sep : Separated B := fun x hx y hy => hs x (sub hx) y (sub hy)
  apply Gate.floor_general (by decide)
  intro hN
  rcases le_total (2 ^ (399922 + (426892 + 3804))) N with hn | hn
  · exact count_large (L := 16156) (C := 426892) (by decide) (by decide) sep many
      (fun x hx => ⟨(hm x (sub hx)).1, (mem_filter.mp hx).2⟩) hf hn
  exact sprout_interpolate hN hn (by decide)

theorem count
    (hp : ∀ s ≤ 145, ∀ x : ResidueGroup s, IsUnit x →
      ‖refLawDft s x‖ ≤ 1 / mixedWeight s)
    (ha : ArcInteger.HighCover) (hd : PacketDiscount.Difficult 525) (N : ℕ) :
    ⌊(1 / 2 ^ (414806 : ℕ) : ℚ) * N⌋₊ ≤ (Five.clockBand N).card := by
  have h := Relax.profile hp
  obtain ⟨G, F, hg, hG, loss, good⟩ :=
    select600_of_profiles h.primitive (ArcInteger.finite_cover ArcInteger.Low.low_checked ha)
      (PacketDiscount.Difficult.rows le_rfl hd) h.offers
  exact short_count NewTree.certificate (Optimized.mixed398 hg hG loss) (fun y hy => (good y hy).2) N

theorem denominator :
    10 ^ 124869 < (2 : ℕ) ^ 414806 ∧ (2 : ℕ) ^ 414806 < 10 ^ 124870 := by decide +kernel

end CollatzLocal.Narrow.FinishGain
end
