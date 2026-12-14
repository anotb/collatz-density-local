module

public import Level.Count.Power.PowerLong
public import Level.Count.Power.PowerTail
public import Level.Count.Power.PowerShort
public import Level.Count.Power.PowerLarge
public import Level.Count.Arc.ArcBase
public import Level.Count.Power.PowerMixed
import Level.Dyadic.Center

/-!
# Transferring a finite gain on the unmarked character

For a violating frequency normalize by the largest magnitude at its
depth. Every unmarked continuation through depth 85 then obeys the old
comparison ratios. A separate exponential bound handles the smaller
depths at short and intermediate skips.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five Five.Marked
noncomputable section

variable {s u : ℕ} {x : ResidueGroup s} {a : ℤ} {A : ℝ}

structure PowerPrices (s : ℕ) (A : ℝ) : Prop where
  large : 1158 ≤ s
  nonneg : 0 ≤ A
  upper : A ≤ 200 * Weight.P s
  live : ∀ d, 85 ≤ d → d ≤ s → ∀ y : ResidueGroup d, IsUnit y →
    A * ‖refLawDft d y‖ ≤ Weight.P s / Weight.P d

namespace PowerPrices

theorem price_le (p : PowerPrices s A) (hx : IsUnit x)
    (k j : ℕ) (hd : 85 ≤ s - j) :
    A * price s k j x unmarked ≤ Weight.P s / Weight.P (s - j) := by
  rw [unmarked_price k (by omega : j < s)]
  exact p.live _ hd (Nat.sub_le s j) _ ((unit_shift hx k).map _)

theorem shallow (p : PowerPrices s A) (x : ResidueGroup s) (k j : ℕ) (hd : s - j < 85) :
    A * price s k j x unmarked ≤ 1 / 100 * Swap.t ^ j := by
  refine (mul_le_of_le_one_right p.nonneg
    (unmarked_bounded.price_le_one ..)).trans ((power_small p.large p.upper).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Weight.t_gt_one.le (by omega)) (by norm_num)

theorem price_t (p : PowerPrices s A) (hx : IsUnit x) (k j : ℕ) :
    A * price s k j x unmarked ≤ Swap.t ^ j := by
  rcases lt_or_ge (s - j) 85 with hd | hd
  · exact (p.shallow x k j hd).trans
      (mul_le_of_le_one_left (pow_pos Weight.t_pos _).le (by norm_num))
  refine (p.price_le hx k j hd).trans ?_
  rw [div_le_iff₀ (Weight.P_pos _)]
  have h := Weight.P_growth (Nat.sub_le s j)
  rwa [Nat.sub_sub_self (by omega : j ≤ s)] at h

private theorem c_lower (hu : u ≤ 550) : 1 / 100 ≤ Medium.c u := by
  have hd : Medium.d u ≤ 143 := by unfold Medium.d Medium.s₀; omega
  unfold Medium.c
  refine le_trans ?_ (pow_le_pow_of_le_one (by norm_num [Medium.b,Swap.t])
    (by norm_num [Medium.b,Swap.t]) hd)
  rw [show Medium.b / Swap.t = 6320 / 6437 by norm_num [Medium.b,Swap.t],
    div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
  exact_mod_cast (show 1 * (6437 : ℕ)^143 ≤ 6320^143 * 100 by decide +kernel)

theorem medium (p : PowerPrices s A) (hl : 165 ≤ u) (hu : u ≤ 550)
    (hy : 200 * (u + 1) < 317 * s) (hx : IsUnit x)
    (he : x = 2 ^ u * (a : ResidueGroup s)) (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    A * ‖refLawDft s x‖ < 1 := by
  have hs := p.large
  have hy' : Medium.s₀ u ≤ s := by unfold Medium.s₀; omega
  rw [← dft_one]
  refine Medium.dft_lt hl hu hy' he ha hb unmarked_bounded p.nonneg ?_ ?_ ?_
  · exact (power_small hs p.upper).trans (mul_le_mul (by norm_num)
      (pow_le_pow_right₀ Weight.t_gt_one.le (by omega))
      (pow_pos Weight.t_pos _).le (by norm_num))
  · intro k j _ hj
    rcases lt_or_ge (s - j) 85 with hd | hd
    · exact (p.shallow x k j hd).trans
        (mul_le_mul_of_nonneg_right (c_lower hu) (pow_pos Weight.t_pos _).le)
    exact (p.price_le hx k j hd).trans (Weight.medium_nat hy' hj (by omega))
  · intro k j _ hj
    have h : 85 ≤ s - j := by unfold Medium.d Medium.s₀ at hj; omega
    exact (p.price_le hx k j h).trans (Weight.low_nat hy' hj)

theorem discount (p : PowerPrices s A) (hx : IsUnit x) :
    A * ‖refLawDft s x‖ < 1 := by
  have hs := p.large
  obtain ⟨v, a, ha, hb, _, _, he⟩ := Binary.center (by omega) x hx
  have hy := (Swap.s0_le_iff.mp (Swap.s0_centered (by omega : 15 ≤ s) ha hb)).2
  rcases le_or_gt v 164 with h | h
  · rw [← dft_one]
    exact power_short (by omega) h he ha hb unmarked_bounded p.nonneg (p.price_t hx)
  rcases le_or_gt v 550 with h' | h'
  · exact p.medium h h' hy hx he ha hb
  rcases le_or_gt v 6000 with h'' | h''
  · rw [← dft_one]
    exact power_large (by omega) h'' hy he ha hb unmarked_bounded p.nonneg
      (p.price_le hx _) (power_tail hs (by omega) p.upper p.nonneg)
  have hp : PowerPivot s A :=
    ⟨p.nonneg, p.upper, fun d hd => p.live d (by omega)⟩
  exact hp.long h''.le hy hx he ha hb

end PowerPrices

end
end CollatzLocal.Narrow
end

/-!
# Converting the finite unmarked estimates to one comparison

The extra factor is 184.5 on the marked weight. Before the power range
we use three individual depths. The discrete comparison with the fifth
power is tightest at 1157, immediately before the terminal branch.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open CollatzPosDens Five
noncomputable section

def PowerAt (s : ℕ) (D : ℝ) : Prop :=
  ∀ x : ResidueGroup s, IsUnit x → ‖refLawDft s x‖ ≤ 1 / D

structure PowerSeed : Prop where
  low : PowerAt 85 11000
  middle : PowerAt 130 48000
  high : PowerAt 190 300000
  main : ∀ s : ℕ, 435 ≤ s → s < 1158 → ∀ x : ResidueGroup s, IsUnit x →
    ‖refLawDft s x‖ ^ 2 ≤ 2.462517 / (s : ℝ) ^ 5

variable {s d : ℕ} {x : ResidueGroup s} {F : ℝ}

theorem PowerAt.mono {D : ℝ} (h : PowerAt d D) (hd : d ≤ s) : PowerAt s D := by
  have h0 (k : ℕ) (y : ResidueGroup k) : clock 1 k y = refLawDft k y := by
    simp only [clock, one_pow, Marked.dft_one]
  intro y hy
  rw [← h0]
  refine clock_mono (norm_one : ‖(1 : ℂ)‖ = 1) ?_ hd y hy
  intro z hz
  rw [h0]
  exact h z hz

private theorem prepower_end : Weight.P 1157 ≤ 157000 := by
  have h : Weight.P 1157 * Weight.b = Weight.top := by
    rw [Weight.P_middle (s := 1157) (by decide) (by decide), Weight.top, mul_assoc, ← pow_succ]
  rw [Weight.b] at h
  linarith only [h, Weight.top_le]

private theorem prepower_step {k : ℕ} (hk : 435 ≤ k) (ht : k < 1157)
    (h : 2.462517 * (184.5 * Weight.P (k + 1)) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 5) :
    2.462517 * (184.5 * Weight.P k) ^ 2 ≤ (k : ℝ) ^ 5 := by
  have h₀ : Weight.P (k + 1) = Weight.P k * Weight.b := by
    rw [Weight.P_middle (s := k + 1) (by omega) (by omega),
      Weight.P_middle (s := k) (by omega) (by omega),
      show k + 1 - 205 = k - 205 + 1 by omega, pow_succ, mul_assoc]
  rw [h₀, ← mul_assoc, mul_pow, ← mul_assoc, Nat.cast_add, Nat.cast_one] at h
  have hk' : (435 : ℝ) ≤ k := by exact_mod_cast hk
  have hh : (k : ℝ) + 1 ≤ 436 / 435 * k := by linarith only [hk']
  apply le_of_mul_le_mul_right _ (pow_pos Weight.b_pos 2)
  refine h.trans ((pow_le_pow_left₀ (by positivity) hh 5).trans ?_)
  rw [mul_pow, mul_comm ((436 / 435 : ℝ) ^ 5)]
  exact mul_le_mul_of_nonneg_left (by norm_num [Weight.b]) (by positivity)

theorem prepower (hs : 435 ≤ s) (ht : s < 1158) :
    2.462517 * (184.5 * Weight.P s) ^ 2 ≤ (s : ℝ) ^ 5 := by
  let Good (d : ℕ) := 435 ≤ d → 2.462517 * (184.5 * Weight.P d) ^ 2 ≤ (d : ℝ) ^ 5
  have hlast : Good 1157 := by
    intro _
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos (by norm_num) (Weight.P_pos _)).le
        (mul_le_mul_of_nonneg_left prepower_end (by norm_num)) 2)
      (by norm_num : (0 : ℝ) ≤ 2.462517)).trans ?_
    norm_num
  have hstep (k : ℕ) (hk : k < 1157) (ih : Good (k + 1)) : Good k :=
    fun h => prepower_step h hk (ih (by omega))
  exact Nat.decreasingInduction (motive := fun k _ => Good k)
    hstep hlast (show s ≤ 1157 by omega) hs

private theorem power_bridge {d u : ℕ} {D : ℝ} (hd : d ≤ s) (hu : s ≤ u)
    (ha : PowerAt d D) (hb : 184.5 * Weight.P u ≤ D) (hx : IsUnit x) :
    184.5 * Weight.P s * ‖refLawDft s x‖ ≤ 1 := by
  have h := (mul_le_mul_of_nonneg_left (Weight.P_mono hu)
    (by norm_num : (0 : ℝ) ≤ 184.5)).trans hb
  have hD := (mul_pos (by norm_num : (0 : ℝ) < 184.5) (Weight.P_pos s)).trans_le h
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
    (by rw [mul_comm]; exact (le_div_iff₀ hD).mp (ha.mono hd x hx))

theorem PowerSeed.weighted (h : PowerSeed) (hs : 85 ≤ s) (ht : s < 1158) (hx : IsUnit x) :
    184.5 * Weight.P s * ‖refLawDft s x‖ ≤ 1 := by
  rcases lt_or_ge s 130 with h₁ | h₁
  · refine power_bridge hs (by omega : s ≤ 129) h.low ?_ hx
    rw [Weight.P_first (s := 129) (by decide) (by decide)]
    norm_num [Swap.t]
  rcases lt_or_ge s 190 with h₂ | h₂
  · refine power_bridge h₁ (by omega : s ≤ 189) h.middle ?_ hx
    rw [Weight.P_first (s := 189) (by decide) (by decide)]
    norm_num [Swap.t]
  rcases lt_or_ge s 435 with h₃ | h₃
  · refine power_bridge h₂ (by omega : s ≤ 434) h.high ?_ hx
    rw [Weight.P_middle (s := 434) (by decide) (by decide)]
    norm_num [Weight.mid,Weight.b,Swap.t]
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow, one_pow]
  refine (mul_le_mul_of_nonneg_left (h.main s h₃ ht x hx) (sq_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul, mul_comm]
  exact prepower h₃ ht

theorem power_from_gain (hs : 1158 ≤ s) (hf : 0 ≤ F) (h : 184.5 * Weight.P s * F ≤ 1) :
    F ^ 2 ≤ 2.46 / (s : ℝ) ^ 5 := by
  have h₀ : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have ht := Weight.top_pos
  have hp := mul_pos (by norm_num : (0 : ℝ) < 184.5) (Weight.P_pos s)
  have hu : F ≤ 1 / (184.5 * Weight.P s) := (le_div_iff₀ hp).mpr (by rwa [mul_comm])
  refine (pow_le_pow_left₀ hf hu 2).trans ?_
  rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos hp _) (by positivity), one_mul,
    mul_pow, Weight.P_sq_last hs, div_pow]
  have he : (1158 : ℝ) ^ 5 ≤ 2.46 * (184.5 ^ 2 * Weight.top ^ 2) := by
    refine le_trans (b := 2.46 * (184.5 ^ 2 * 157872 ^ 2)) (by norm_num) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) Weight.top_ge _) (by norm_num)) (by norm_num)
  calc
    _ = (1158 : ℝ) ^ 5 * ((s : ℝ) ^ 5 / 1158 ^ 5) := by field_simp
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (s : ℝ) ^ 5 / 1158 ^ 5)

end
end CollatzLocal.Narrow
end

/-!
# Global power bound from a bounded list of depths

The finite numerical input ends at depth 1157. The induction above it
uses no further sampling of numerators.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five
noncomputable section

variable {s : ℕ} {x : ResidueGroup s}

theorem PowerSeed.gain (h : PowerSeed) (hs : 85 ≤ s) (hx : IsUnit x) :
    184.5 * Weight.P s * ‖refLawDft s x‖ ≤ 1 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases lt_or_ge s 1158 with ht | ht
    · exact h.weighted hs ht hx
    let f (u : (ResidueGroup s)ˣ) := ‖refLawDft s (u : ResidueGroup s)‖
    obtain ⟨w, -, hw⟩ := exists_max_image univ f univ_nonempty
    have bound (y : ResidueGroup s) (hy : IsUnit y) : ‖refLawDft s y‖ ≤ f w := by
      obtain ⟨v, rfl⟩ := hy
      exact hw v (mem_univ _)
    refine (mul_le_mul_of_nonneg_left (bound x hx)
      (mul_pos (by norm_num) (Weight.P_pos _)).le).trans ?_
    let V := 184.5 * Weight.P s * f w
    change V ≤ 1
    by_contra! bad
    have hp : 0 < V := zero_lt_one.trans bad
    have hc : ∀ d, 85 ≤ d → d ≤ s → ∀ y : ResidueGroup d, IsUnit y →
        184.5 * Weight.P d * ‖refLawDft d y‖ ≤ V := by
      intro d hd hds y hy
      rcases hds.eq_or_lt with rfl | hlt
      · exact mul_le_mul_of_nonneg_left (bound y hy) (mul_pos (by norm_num) (Weight.P_pos _)).le
      exact (ih _ hlt hd hy).trans bad.le
    have hs' := Weight.P_pos s
    have hA : PowerPrices s (184.5 * Weight.P s / V) := by
      refine ⟨ht, by positivity, (div_le_self (by positivity) bad.le).trans
        (mul_le_mul_of_nonneg_right (by norm_num) hs'.le), ?_⟩
      intro d hd hds y hy
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hp (Weight.P_pos _)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hc d hd hds y hy) hs'.le)
      ring
    have hlt := hA.discount w.isUnit
    change 184.5 * Weight.P s / V * f w < 1 at hlt
    rw [div_mul_eq_mul_div, div_self hp.ne'] at hlt
    exact lt_irrefl _ hlt

theorem PowerSeed.global (h : PowerSeed) (hs : 435 ≤ s) (x : ResidueGroup s) (hx : IsUnit x) :
    ‖refLawDft s x‖ ^ 2 ≤ 2.462517 / (s : ℝ) ^ 5 := by
  rcases lt_or_ge s 1158 with ht | ht
  · exact h.main s hs ht x hx
  exact (power_from_gain ht (norm_nonneg _) (h.gain (by omega) hx)).trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem unmarked_power (h : PowerSeed) (s : ℕ) (hs : 435 ≤ s) (x : ResidueGroup s)
    (hx : IsUnit x) : ‖refLawDft s x‖ ^ 2 ≤ 2.5 / (s : ℝ) ^ 5 :=
  (h.global hs x hx).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

/-- The full finite hypothesis shared by the early selector and the
high-conductor estimate. -/
def FiniteProfile : Prop :=
  ∀ d : ℕ, d < 1158 → ∀ y : ResidueGroup d, IsUnit y →
    ‖refLawDft d y‖ ≤ 1 / mixedWeight d

theorem FiniteProfile.seed (h : FiniteProfile) : PowerSeed := by
  have early (d D : ℕ) (hd : d < 1158) (hD : 0 < D)
      (he : D * earlyDen 190 d ≤ earlyNum 10790 10320 190 d) :
      PowerAt d D := by
    have hle : (D : ℝ) ≤ earlyWeight 10790 10320 190 d := by
      rw [earlyWeight, le_div_iff₀ (by unfold earlyDen; positivity)]
      exact_mod_cast he
    intro y hy
    refine (h d hd y hy).trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr hD) ?_)
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right hle))
  constructor
  · simpa only [Nat.cast_ofNat] using early 85 11000 (by decide) (by decide) (by decide +kernel)
  · simpa only [Nat.cast_ofNat] using early 130 48000 (by decide) (by decide) (by decide +kernel)
  · simpa only [Nat.cast_ofNat] using early 190 300000 (by decide) (by decide) (by decide +kernel)
  intro d hd ht y hy
  have he := (h d ht y hy).trans (one_div_le_one_div_of_le
    (unmarkedWeight_pos d) (show unmarkedWeight d ≤ mixedWeight d from le_max_left _ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  rw [div_pow, one_pow]
  exact (unmarkedWeight_fifths hd).2

theorem mixedWeight_plateau {s : ℕ} (hs : 435 ≤ s) : mixedWeight s = unmarkedWeight s := by
  have hb : 400000 ≤ unmarkedWeight s := by
    apply le_of_sq_le_sq _ (unmarkedWeight_pos _).le
    rw [unmarkedWeight_late hs]
    have hw : (1 : ℝ) ≤ (s : ℝ) ^ 5 / 435 ^ 5 := (one_le_div (by positivity)).mpr
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hs) _)
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) hw)
    exact pow_le_pow_left₀ (by norm_num) ((by norm_num : (400000 : ℝ) ≤ 2514974.5).trans
      unmarkedWeight_boundary.1) _
  have he (a b stop : ℕ) (ht : stop ≤ 190)
      (hh : earlyNum a b stop 435 ≤ 400000 * earlyDen stop 435) :
      earlyWeight a b stop s ≤ unmarkedWeight s := by
    have hu : earlyWeight a b stop s = earlyWeight a b stop 435 := by
      have hz : localSeed s = 69390 := by unfold localSeed; split <;> omega
      unfold earlyWeight earlyNum earlyDen
      rw [hz, min_eq_right (by omega : 69 ≤ s - 16), min_eq_right (by omega : stop ≤ s),
        min_eq_right (by omega : stop ≤ 435)]
      rfl
    rw [hu, earlyWeight]
    refine le_trans ?_ hb
    rw [div_le_iff₀ (by unfold earlyDen; positivity)]
    exact_mod_cast hh
  rw [mixedWeight, max_eq_left]
  exact max_le (he _ _ _ (by decide) (by decide +kernel))
    (max_le (he _ _ _ (by decide) (by decide +kernel))
      (he _ _ _ (by decide) (by decide +kernel)))

theorem FiniteProfile.extend (h : FiniteProfile) : MixedProfile := by
  intro s x hx
  rcases lt_or_ge s 1158 with ht | ht
  · exact h s ht x hx
  have hs : 435 ≤ s := by omega
  rw [mixedWeight_plateau hs]
  apply le_of_sq_le_sq _ (one_div_nonneg.mpr (unmarkedWeight_pos s).le)
  rw [div_pow, one_pow]
  exact (power_from_gain ht (norm_nonneg _) (h.seed.gain (by omega) hx)).trans
    (unmarkedWeight_fifths hs).1

end
end CollatzLocal.Narrow
end
