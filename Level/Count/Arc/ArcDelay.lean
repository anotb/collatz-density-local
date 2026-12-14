module

public import Level.Count.Power.PowerProfile
public import Level.Count.Forecast.ForecastWait
import CollatzPosDens.Transfer.ResidueMap
public import Level.Five.PrefixMarkGroup

/-!
# Observing the clock before the last primitive digit

At depth s with k unobserved final waits, the mark is set at the
(s-k)-th wait. Condition on those waits first. The remaining k waits
supply a bounded factor depending only on the time already observed.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked
noncomputable section

variable {s d k cap : ℕ}

def delayWeight (s : ℕ) : ℝ := unmarkedWeight (s+9)
def delayCut (s : ℕ) : ℕ := (317*s+3000)/200
def fairAtom (n j : ℕ) : ℝ := (n.choose j : ℝ) / 2^n
def delayTail (n m : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), if m ≤ j then fairAtom n j else 0

def delayCharge (x : ResidueGroup s) (n j : ℕ) : ℝ :=
  if j < s then delayWeight s * ‖Binary.packet s n j x‖ / 2^n / delayWeight (s-j)
  else 0

def DelayRows (cap : ℕ) : Prop :=
  ∀ s : ℕ, 41 ≤ s → s ≤ cap → ∀ x : ResidueGroup s, IsUnit x →
    ∃ n ≤ delayCut s, ∑ j ∈ range (n+1), delayCharge x n j ≤ 0.999

structure DelayLedger (cap k : ℕ) (D : ℕ → ℝ) : Prop where
  nonneg : ∀ s ≤ cap, 0 ≤ D s
  mono : ∀ t s, t ≤ s → s ≤ cap → D t ≤ D s
  step : ∀ s : ℕ, k < s → s ≤ cap → delayWeight s ≤ D s ∨
    41 ≤ s ∧ ∃ (L j : ℕ) (p : ℝ), L ≤ delayCut s ∧ 1 ≤ j ∧ j ≤ min L (s-k) ∧
      delayTail (delayCut s) (s-k) ≤ p ∧ 1000 * delayTail L (s-k) ≤ p ∧
      1000 * delayWeight s * (1 - delayTail L j) ≤ 1 ∧
      0.999 * D (s-j) + delayWeight s * p ≤ 0.999 * D s

theorem delayWeight_pos (s : ℕ) : 0 < delayWeight s := unmarkedWeight_pos _

theorem delayWeight_one (s : ℕ) : 1 ≤ delayWeight s := by
  suffices h : ∀ n, 1 ≤ unmarkedWeight n from h _
  intro n
  have hd : unmarkedDen n ≤ unmarkedNum n := by
    rw [unmarkedDen, show min n 435 = min n 1 + min (n-1) 14 +
      min (n-15) 70 + min (n-85) 350 by omega, pow_add, pow_add, pow_add, unmarkedNum]
    gcongr <;> norm_num
  have h1 : (1 : ℝ) ≤ (unmarkedNum n : ℝ) / unmarkedDen n :=
    (one_le_div (by exact_mod_cast unmarkedDen_pos n)).mpr (by exact_mod_cast hd)
  have h2 : (1 : ℝ) ≤ ((max n 435 : ℕ) : ℝ)^5 / 435^5 := by
    apply (one_le_div (by norm_num : (0 : ℝ) < 435^5)).mpr
    exact_mod_cast Nat.pow_le_pow_left (le_max_right n 435) 5
  exact one_le_mul_of_one_le_of_one_le h1 (by
    simpa using Real.sqrt_le_sqrt h2)

theorem delayTail_pos (n k : ℕ) : 0 ≤ delayTail n k :=
  sum_nonneg fun _ _ => by unfold fairAtom; split <;> positivity

theorem fairAtom_sum (n : ℕ) : ∑ j ∈ range (n+1), fairAtom n j = 1 := by
  simp only [fairAtom, ← sum_div, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
    Nat.cast_ofNat]
  exact div_self (by positivity)

@[simp] theorem delayTail_zero (n : ℕ) : delayTail n 0 = 1 := by
  simp [delayTail, fairAtom_sum]

theorem delayTail_compl (n k : ℕ) :
    (∑ j ∈ range (n+1), if j < k then fairAtom n j else 0) = 1 - delayTail n k := by
  rw [eq_sub_iff_add_eq, delayTail, ← sum_add_distrib, ← fairAtom_sum n]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_ge j k with h | h
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mpr h]

private theorem tail_words (n m : ℕ) :
    delayTail n m =
      (∑ w ∈ allWords n, if m ≤ ones w then (1 : ℝ) else 0) / 2^n := by
  rw [delayTail, Kraw.sum_words_count n (fun j => if m ≤ j then 1 else 0), sum_div]
  exact sum_congr rfl fun _ _ => by unfold fairAtom; split <;> simp

theorem delayTail_mono (m : ℕ) : Monotone (fun n => delayTail n m) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [tail_words, tail_words, Kraw.sum_words_cons, pow_succ, div_le_div_iff₀
    (by positivity) (by positivity)]
  rw [← mul_assoc, mul_right_comm _ ((2 : ℝ)^n)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_two, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [show ones (false :: w) = ones w by simp [ones],
    show ones (true :: w) = ones w + 1 by simp [ones]]
  by_cases hm : m ≤ ones w
  · simp [hm, hm.trans (Nat.le_succ _)]
  simp only [ite_eq_right hm]
  split <;> norm_num

private theorem reduce_partial (d : ℕ) {j : ℕ} (hj : j ≤ s)
    (y : ResidueGroup s) (f : ℕ → ℂ) :
    core s d (3 ^ j * y) f =
      core (s-j) d (residueReduction (Nat.sub_le s j) y) f := by
  obtain ⟨e, rfl⟩ : ∃ e, s = e + j := ⟨s-j, (Nat.sub_add_cancel hj).symm⟩
  have he (t : ℕ) (ht : t = e) (hle : t ≤ e+j) :
      core (e+j) d (3^j * y) f = core t d (residueReduction hle y) f := by
    subst t
    unfold core
    refine tsum_congr fun w => ?_
    rw [term, term, mul_left_comm _ (3 ^ j), ← mul_neg, fxChar_three_pow_mul,
      map_neg (residueReduction _), map_mul (residueReduction _), residueReduction_dyadicRed]
  exact he _ (Nat.add_sub_cancel e j) _

private theorem charge_nonneg (x : ResidueGroup s) (n j : ℕ) :
    0 ≤ delayCharge x n j := by
  rw [delayCharge]
  have h := delayWeight_pos s
  have h' := delayWeight_pos (s-j)
  split <;> positivity

private theorem cut_estimate {x : ResidueGroup s} (hx : IsUnit x)
    {f : ℕ → ℂ} (hf : Bounded f) {n b : ℕ} {Q R : ℝ} (hq : 0 ≤ Q) (hr : 0 ≤ R)
    (charge : ∑ j ∈ range (n+1), delayCharge x n j ≤ 0.999)
    (early : ∀ j < s-k, j < b → ∀ y : ResidueGroup (s-j), IsUnit y →
      delayWeight (s-j) * ‖core (s-j) (s-j-k) y (shift n f)‖ ≤ Q)
    (late : ∀ j < s-k, b ≤ j → ∀ y : ResidueGroup (s-j), IsUnit y →
      delayWeight (s-j) * ‖core (s-j) (s-j-k) y (shift n f)‖ ≤ R) :
    delayWeight s * ‖core s (s-k) x f‖ ≤
      delayWeight s * (delayTail n (s-k) + Q * (1 - delayTail n b)) + R * 0.999 := by
  have hp := delayWeight_pos s
  have h0 := congrArg norm (core_grouped s (s-k) n x hf)
  rw [norm_mul, norm_pow, Complex.norm_ofNat] at h0
  have h1 : delayWeight s * ‖core s (s-k) x f‖ ≤
      ∑ j ∈ range (n+1), delayWeight s * ‖fiber s (s-k) n j x f‖ / 2^n := by
    rw [← sum_div, ← mul_sum, le_div_iff₀ (by positivity), mul_assoc, mul_comm _ (2^n),
      h0]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp.le
  refine h1.trans (le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left charge hr)))
  rw [← delayTail_compl, delayTail, mul_sum, ← sum_add_distrib, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have he := mul_nonneg hr (charge_nonneg x n j)
  have hu : 0 ≤ fairAtom n j := by unfold fairAtom; positivity
  rcases lt_or_ge j (s-k) with hj | hj
  · let y := residueReduction (Nat.sub_le s j) (x * 2⁻¹^n)
    have hy : IsUnit y := (unit_shift hx n).map _
    have hjs : j < s := by omega
    rw [ite_eq_right (not_le.mpr hj), zero_add, fiber_lt hj, norm_mul,
      reduce_partial _ hjs.le, show s-k-j = s-j-k by omega]
    rcases lt_or_ge j b with hb | hb
    · rw [ite_eq_left hb]
      have hd := (le_mul_of_one_le_left
        (norm_nonneg (core (s-j) (s-j-k) y (shift n f))) (delayWeight_one (s-j))).trans (early j hj hb y hy)
      refine le_add_of_le_of_nonneg ?_ he
      calc
        _ ≤ delayWeight s * ((n.choose j : ℝ) * Q) / 2^n := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_packet_le ..) hd
            (norm_nonneg _) (by positivity)) hp.le
        _ = _ := by rw [fairAtom]; ring
    rw [ite_eq_right (not_lt.mpr hb), mul_zero, mul_zero, zero_add, mul_comm R]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (late j hj hb y hy)
      (charge_nonneg x n j))
    have hn := delayWeight_pos (s-j)
    rw [delayCharge, ite_eq_left hjs]
    unfold y
    exact le_of_eq (by field_simp)
  rw [ite_eq_left hj]
  refine le_add_of_le_of_nonneg ?_ he
  have hpos : 0 ≤ (if j < b then fairAtom n j else 0) := by split; exacts [hu,le_rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hq hpos)) hp.le)
  rw [fairAtom, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hf.norm_fiber_le ..) hp.le) (by positivity)

private theorem contract {k s : ℕ} {D : ℕ → ℝ} {Q : ℝ} {x : ResidueGroup s}
    (hx : IsUnit x) {f : ℕ → ℂ} (hf : Bounded f) (hk : k < s) (hs : s ≤ cap)
    (h : DelayLedger cap k D) (rows : DelayRows cap) (hb : D s < Q)
    (hfull : ∀ j < s-k, ∀ y : ResidueGroup (s-j), IsUnit y →
      ∀ g : ℕ → ℂ, Bounded g → delayWeight (s-j) * ‖core (s-j) (s-j-k) y g‖ ≤ Q)
    (hprev : ∀ j < s-k, 0 < j → ∀ y : ResidueGroup (s-j), IsUnit y →
      ∀ g : ℕ → ℂ, Bounded g → delayWeight (s-j) * ‖core (s-j) (s-j-k) y g‖ ≤ D (s-j)) :
    delayWeight s * ‖core s (s-k) x f‖ ≤ 0.999 * Q + 0.001 * D s := by
  have hp := (delayWeight_pos s).le
  have hq := (h.nonneg s hs).trans hb.le
  rcases h.step s hk hs with h0 | ⟨h41, L, b, p, hL, h1, h2, hv, hl, hlow, hd⟩
  · have he := (mul_le_of_le_one_right hp (hf.norm_core_le_one s (s-k) x)).trans h0
    linarith only [he,hb]
  obtain ⟨n, hn, hc⟩ := rows s h41 hs x hx
  have hm := h.nonneg (s-b) ((Nat.sub_le s b).trans hs)
  rcases le_total n L with hh | hh
  · have he := cut_estimate (k := k) (b := 0) (R := Q) hx hf hq hq hc
      (fun j hj _ y hy => hfull j hj y hy _ (hf.shift n))
      (fun j hj _ y hy => hfull j hj y hy _ (hf.shift n))
    rw [delayTail_zero, sub_self, mul_zero, add_zero] at he
    have ha : 1000 * delayTail n (s-k) ≤ p :=
      (mul_le_mul_of_nonneg_left (delayTail_mono (s-k) hh) (by norm_num)).trans hl
    linarith only [he, mul_le_mul_of_nonneg_left ha hp, hd, hm, h.nonneg s hs]
  have he := cut_estimate (k := k) (b := b) (R := D (s-b)) hx hf hq hm hc
    (fun j hj _ y hy => hfull j hj y hy _ (hf.shift n))
    (fun j hj hbj y hy =>
      (hprev j hj (h1.trans hbj) y hy _ (hf.shift n)).trans
        (h.mono (s-j) (s-b) (by omega) (by omega)))
  have ha := (delayTail_mono (s-k) hn).trans hv
  have hsmall : 1000 * delayWeight s * (1 - delayTail n b) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (delayTail_mono b hh) _)
      (by positivity : 0 ≤ 1000 * delayWeight s)).trans hlow
  linarith only [he, hd, mul_le_mul_of_nonneg_left ha hp,
    mul_le_mul_of_nonneg_left hsmall hq, hb]

theorem DelayLedger.bound {D : ℕ → ℝ} (h : DelayLedger cap k D)
    (rows : DelayRows cap) (hk : k < s) (hs : s ≤ cap)
    (x : ResidueGroup s) (hx : IsUnit x) (f : ℕ → ℂ) (hf : Bounded f) :
    delayWeight s * ‖core s (s-k) x f‖ ≤ D s := by
  induction s using Nat.strong_induction_on generalizing f with
  | h s ih =>
    let S : Set ℝ := {a | ∃ y : ResidueGroup s, IsUnit y ∧ ∃ g : ℕ → ℂ, Bounded g ∧
      a = delayWeight s * ‖core s (s-k) y g‖}
    have hu : BddAbove S := by
      refine ⟨delayWeight s, ?_⟩
      rintro _ ⟨y, _, g, hg, rfl⟩
      exact mul_le_of_le_one_right (delayWeight_pos s).le (hg.norm_core_le_one ..)
    have hx' : delayWeight s * ‖core s (s-k) x f‖ ∈ S := ⟨x,hx,f,hf,rfl⟩
    apply (le_csSup hu hx').trans
    by_contra! hb
    have hp : ∀ j < s-k, 0 < j → ∀ y : ResidueGroup (s-j), IsUnit y →
        ∀ g : ℕ → ℂ, Bounded g →
          delayWeight (s-j) * ‖core (s-j) (s-j-k) y g‖ ≤ D (s-j) :=
      fun j hj h0 => ih (s-j) (by omega) (by omega) (by omega)
    have he : sSup S ≤ 0.999 * sSup S + 0.001 * D s := by
      refine csSup_le ⟨_, hx'⟩ ?_
      rintro _ ⟨y, hy, g, hg, rfl⟩
      refine contract hy hg hk hs h rows hb ?_ hp
      intro j hj z hz F hF
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact le_csSup hu ⟨z,hz,F,hF,rfl⟩
      exact (hp j hj hpos z hz F hF).trans
        ((h.mono _ _ (Nat.sub_le _ _) hs).trans hb.le)
    linarith only [he,hb]

/-! # Reassembling the unmarked suffix -/

def delayValue (hk : k ≤ s) (x : ResidueGroup s) (f : ℕ → ℂ) : ℂ :=
  ∑' w : {w : Word | w.length = s-k}, term s x f w.1 *
    refLawDft k (residueReduction hk (x * 2⁻¹ ^ w.1.valSum))

private theorem delay_append (x : ResidueGroup s) (u v : Word) :
    term s x (fun _ => 1) (u ++ v) =
      term s x (fun _ => 1) u *
        term s (3 ^ u.length * (x * 2⁻¹ ^ u.valSum)) (fun _ => 1) v := by
  have he (t z : ResidueGroup s) :
      -((t + 3 ^ u.length * 2⁻¹ ^ u.valSum * z) * x) =
        -(t * x) + -(z * (3 ^ u.length * (x * 2⁻¹ ^ u.valSum))) := by ring
  rw [term, term, term, Word.valSum_append, pow_add, mul_inv,
    dyadicRed_off_append, dyadicRed_weight, he, AddChar.map_add_eq_mul]
  ring

theorem delayValue_one (hk : k ≤ s) (x : ResidueGroup s) :
    delayValue hk x (fun _ => 1) = refLawDft s x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : Bounded (fun _ => 1) := fun _ => by simp
  have hs := (h1.summable_norm (k+d) (d+k) x).of_norm
  rw [← (waitAppendEquiv d k).summable_iff] at hs
  have he : refLawDft (k+d) x = core (k+d) (d+k) x (fun _ => 1) := by
    simpa only [Nat.add_comm d k, dft] using (dft_one _ x).symm
  rw [he, delayValue, Nat.add_sub_cancel_left, core, ← (waitAppendEquiv d k).tsum_eq]
  refine HasSum.tsum_eq (hs.hasSum.prod_fiberwise fun u => ?_)
  change HasSum (fun v : {w : Word | w.length = k} =>
    term (k+d) x (fun _ => 1) (u.1 ++ v.1)) (term (k+d) x (fun _ => 1) u.1 *
      refLawDft k (residueReduction hk (x * 2⁻¹ ^ u.1.valSum)))
  have hu : u.1.length = d := u.2
  simp only [delay_append, hu]
  rw [← dft_one, ← core_reduce k d]
  exact (h1.summable_norm _ _ _).of_norm.hasSum.mul_left _

variable {x : ResidueGroup s} {F : ℕ → ℝ} {U B : ℝ}

/-- Center the mark at one half, using the supremum at the unmarked
suffix as normalization. The remaining mark depends only on the elapsed time. -/
private theorem delay_center (hk : k ≤ s) (hx : IsUnit x)
    (hU : ‖refLawDft s x‖ ≤ U)
    (hB : ∀ y : ResidueGroup k, IsUnit y → ‖refLawDft k y‖ ≤ B)
    (hpos : 0 < B) (hF : ForecastTest F) :
    ∃ g : ℕ → ℂ, Bounded g ∧
      ‖delayValue hk x (fun t => (F t : ℂ))‖ ≤ (U + B * ‖core s (s-k) x g‖) / 2 := by
  let suffix (t : ℕ) := refLawDft k (residueReduction hk (x * 2⁻¹ ^ t))
  have hs : Bounded suffix := by
    intro t
    unfold suffix
    rw [← dft_one]
    exact Bounded.norm_dft_le_one (fun _ => by simp) _ _
  let g (t : ℕ) : ℂ := ((2 * F t - 1 : ℝ) : ℂ) * suffix t / (B : ℂ)
  have hg : Bounded g := by
    intro t
    unfold g
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
    have ht : |2 * F t - 1| ≤ 1 := by
      obtain ⟨hl, hu⟩ := hF t
      rw [abs_le]
      constructor <;> linarith only [hl, hu]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans
      (hB _ ((unit_shift hx t).map _))
  refine ⟨g, hg, ?_⟩
  have hu : delayValue hk x (fun _ => 1) = core s (s-k) x suffix := by
    unfold delayValue core
    refine tsum_congr fun w => ?_
    simp only [term, mul_one, suffix]
  have he : 2 * delayValue hk x (fun t => (F t : ℂ)) =
      refLawDft s x + (B : ℂ) * core s (s-k) x g := by
    rw [← delayValue_one hk, hu, core, core, delayValue, ← tsum_mul_left, ← tsum_mul_left,
      ← ((hs.summable_norm s (s-k) x).of_norm).tsum_add
        ((hg.summable_norm s (s-k) x).of_norm.mul_left (B : ℂ))]
    refine tsum_congr fun w => ?_
    have hb : (B : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    unfold term g suffix
    push_cast
    field_simp
    <;> ring
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm,
    ← Complex.norm_ofNat (n := 2), ← norm_mul, he]
  refine (norm_add_le _ _).trans (add_le_add hU ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]

theorem delay_half (hk : k ≤ s) (hx : IsUnit x)
    (hU : ‖refLawDft s x‖ ≤ U)
    (hB : ∀ y : ResidueGroup k, IsUnit y → ‖refLawDft k y‖ ≤ B)
    (hpos : 0 < B) (hF : ForecastTest F) :
    ‖delayValue hk x (fun t => (F t : ℂ))‖ ≤ (U + B) / 2 := by
  obtain ⟨g,hg,he⟩ := delay_center hk hx hU hB hpos hF
  exact he.trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_of_le_one_right hpos.le (hg.norm_core_le_one ..)))
    (by norm_num))

theorem DelayLedger.half {D : ℕ → ℝ} (h : DelayLedger cap k D)
    (rows : DelayRows cap) (hk : k < s) (hs : s ≤ cap) (hx : IsUnit x)
    (hU : ‖refLawDft s x‖ ≤ U)
    (hB : ∀ y : ResidueGroup k, IsUnit y → ‖refLawDft k y‖ ≤ B)
    (hpos : 0 < B) (hF : ForecastTest F) :
    ‖delayValue hk.le x (fun t => (F t : ℂ))‖ ≤
      (U + min B (B * D s / delayWeight s)) / 2 := by
  obtain ⟨g,hg,he⟩ := delay_center hk.le hx hU hB hpos hF
  refine he.trans (div_le_div_of_nonneg_right (add_le_add le_rfl (le_min
    (mul_le_of_le_one_right hpos.le (hg.norm_core_le_one ..)) ?_)) (by norm_num))
  rw [le_div_iff₀ (delayWeight_pos s), mul_assoc, mul_comm _ (delayWeight s)]
  exact mul_le_mul_of_nonneg_left (h.bound rows hk hs x hx g hg) hpos.le

end
end CollatzLocal.Narrow
end
