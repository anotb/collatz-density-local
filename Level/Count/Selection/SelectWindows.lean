module

public import Level.Count.Selection.SelectFinish
public import Level.Count.Selection.SelectTests
public import Level.Dyadic.Bin
public import Level.Count.Comparison.LateWindow
public import Level.Count.Forecast.ForecastWait
public import Level.Five.MarkedStreamCut
public import Level.Count.Arc.ArcCombined
public import Level.Count.Arc.ArcDelay

/-!
# The head and clock probabilities as exact dyadic fractions

The added bits form a binomial interval. The final one of a clocked
suffix is fixed, so conditioning on its position gives a telescoping
difference of two cumulative binomial probabilities.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option maxRecDepth 4096

attribute [local irreducible] frameSuffixes wordsUpTo

variable {i H l h n : ℕ}

private theorem capBits_eq (H : ℕ) (hi : 434 ≤ i) :
    capBits H i i =
      ∑ j ∈ range (H - 1028 + 1) with 434 + j ≤ i ∧ i ≤ 519 + j, (H - 1028).choose j := by
  unfold capBits
  rw [sum_filter]
  split
  next h =>
    symm
    have diff {a b c : ℕ} (h : a+b=c) : a = c-b := by omega
    apply diff
    rw [selectCDF_cut, selectCDF_cut, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> omega
  next h =>
    rw [Nat.sub_zero, selectCDF_cut]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> omega

theorem countBits_cdf (H : ℕ) (hi : 434 ≤ i) :
    bmass (countBits H i) = (capBits H i i : ℝ) / ((2^(H-1028) : ℕ) : ℝ) := by
  rw [capBits_eq H hi, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, sum_div, countBits_mass]

private theorem select_survival_step (n k : ℕ) :
    (n.choose k : ℝ) / 2^(n+1) =
      (selectCDF n k : ℝ) / 2^n - (selectCDF (n+1) k : ℝ) / 2^(n+1) := by
  have he : (selectCDF (n+1) k : ℝ) + n.choose k = 2 * selectCDF n k := by
    exact_mod_cast selectCDF_pascal n k
  rw [pow_succ]
  field_simp
  linarith only [he]

private theorem select_survival (n d k : ℕ) :
    (∑ u ∈ Ioc n (n+d), (↑((u-1).choose k) : ℝ) / 2^u) =
      (selectCDF n k : ℝ) / 2^n - (selectCDF (n+d) k : ℝ) / 2^(n+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he : Ioc n (n+(d+1)) = insert (n+d+1) (Ioc n (n+d)) := by
      ext u
      simp only [mem_Ioc, mem_insert]
      omega
    have hn : n+d+1 ∉ Ioc n (n+d) := fun h => by
      have := (mem_Ioc.mp h).2
      omega
    rw [he, sum_insert hn, ih, Nat.add_sub_cancel, select_survival_step, Nat.add_assoc]
    ring

private theorem frameSuffixes_row (hh : H < 4088) (hi : i ≤ 2043)
    (hn : n ∈ Ioc (4087 - H) (4223 - H)) :
    ((frameSuffixes H i).filter fun v => v.length = n) =
      ((allWords (n-1)).filter fun v => ones v = 2043-i).image fun v => v ++ [true] := by
  rw [mem_Ioc] at hn
  ext v
  rw [mem_filter, mem_frameSuffixes, mem_image]
  constructor
  · rintro ⟨⟨hd,hf,_,_⟩,hl⟩
    obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp hf
    refine ⟨u,?_,hu.symm⟩
    rw [mem_filter, mem_allWords]
    rw [hu,ones_append, show ones [true] = 1 by rfl] at hd
    rw [hu,List.length_append,List.length_singleton] at hl
    omega
  · rintro ⟨u,hu,rfl⟩
    rw [mem_filter,mem_allWords] at hu
    rw [ones_append, show ones [true] = 1 by rfl, List.length_append, List.length_singleton,
      List.getLast?_append_of_ne_nil u (by simp : [true] ≠ [])]
    exact ⟨⟨by omega, rfl, by omega, by omega⟩, by omega⟩

private theorem frameSuffixes_sum (hh : H < 4088) (hi : i ≤ 2043) :
    bmass (frameSuffixes H i) =
      ∑ n ∈ Ioc (4087 - H) (4223 - H), (↑((n-1).choose (2043-i)) : ℝ) / 2^n := by
  have hmem (v : BWord) (hv : v ∈ frameSuffixes H i) :
      v.length ∈ Ioc (4087 - H) (4223 - H) := by
    rw [mem_frameSuffixes] at hv
    rw [mem_Ioc]
    omega
  have hinj : Function.Injective (fun v : BWord => v ++ [true]) :=
    fun _ _ h => List.append_cancel_right h
  rw [bmass, ← sum_fiberwise_of_maps_to (g := List.length) hmem]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_congr rfl (fun v hv => congrArg (fun t : ℕ => ((2 : ℝ)^t)⁻¹)
      (mem_filter.mp hv).2), sum_const, nsmul_eq_mul, frameSuffixes_row hh hi hn,
    card_image_of_injective _ hinj, Binary.bin_card, div_eq_mul_inv]

theorem frameSuffixes_cdf (hh : H < 4088) (hi : i ≤ 2043) :
    bmass (frameSuffixes H i) = (capLast H i i : ℝ) / ((2^(4223 - H) : ℕ) : ℝ) := by
  have he := select_survival (4087 - H) 136 (2043-i)
  rw [show 4087 - H+136 = 4223 - H by omega, ← frameSuffixes_sum hh hi] at he
  have hp : (2 : ℝ)^(4223 - H) = 2^(4087 - H) * 2^136 := by
    rw [← pow_add, show 4087 - H+136 = 4223 - H by omega]
  have h : bmass (frameSuffixes H i) * 2^(4223 - H) + selectCDF (4223 - H) (2043-i) =
      (selectCDF (4087 - H) (2043-i) : ℝ) * 2^136 := by
    rw [he, hp]
    field_simp
    ring
  have hn : 0 ≤ bmass (frameSuffixes H i) * 2^(4223 - H) :=
    mul_nonneg (select_mass_nonneg _) (by positivity)
  have hle : selectCDF (4223 - H) (2043-i) ≤ selectCDF (4087 - H) (2043-i) * 2^136 := by
    exact_mod_cast (le_add_of_nonneg_left hn).trans_eq h
  rw [capLast, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    eq_div_iff (by positivity), eq_sub_iff_add_eq]
  exact h

end CollatzLocal.Narrow
end

/-!
# The exact list of rates requiring cancellation

The scalar checks compare an entire time window or a listed digit
with the positive root of the quadratic price test. The full window
case cannot occur when the trivial transform estimate is insufficient.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

set_option maxRecDepth 6144
attribute [local irreducible] frameSuffixes countBits

theorem rateLimit_reduction {j i : ℕ} (hj : j < 45) (hi : i ∈ frameCounts (selectBit j))
    (hfail : rateLimit j i < bmass (frameSuffixes (selectBit j) i)) :
    NeedsRate j i ∧ (rateDigit j i : ℝ) / 2^28 ≤ rateLimit j i := by
  let H := selectBit j
  let R := capBits H i i
  let T := 2^(H-1028)
  let P := capLast H i i
  let U := 2^(4223 - H)
  have hl : 434 ≤ i := (mem_Icc.mp hi).1
  have hu : i ≤ finalCount j := (mem_Icc.mp hi).2
  have hx : i ≤ 2043 := (mem_Icc.mp hi).2.trans (min_le_left _ _)
  have hh : H < 4088 := (selectBit_before j hj).2.1
  have he : rateLimit j i = (chargeLine j).limit i ((R : ℝ)/T) ((P : ℝ)/U) := by
    rw [rateLimit, countBits_cdf H hl, frameSuffixes_cdf hh hx]
  rw [he, frameSuffixes_cdf hh hx] at hfail
  rw [he]
  rcases (chargeBands_all j hj).at_count hl hu with cen | ⟨l,h,hl',hh',side⟩
  · by_cases hr : NeedsRate j i
    · have hc : chargeTest j i R T P U (rateDigit j i) (2^28) := by
        simpa only [centerTest, ite_eq_left hr] using cen
      have h := chargeLine_lower (hc.credit hj (by unfold T; positivity)
        (by unfold U; positivity) (by positivity)) hfail
      exact ⟨hr, by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h⟩
    · have hc : chargeTest j i R T P U P U := by
        simpa only [centerTest, ite_eq_right hr] using cen
      exact (not_le.mpr hfail (chargeLine_lower (hc.credit hj (by unfold T; positivity)
        (by unfold U; positivity) (by unfold U; positivity)) hfail)).elim
  · exact (not_le.mpr hfail (chargeLine_lower ((side.point hl' hh').credit hj hl) hfail)).elim

end CollatzLocal.Narrow
end

/-!
# Locating the time mark relative to the last primitive digit

Before the marked one the remaining waiting times are averaged into the
mark. After that one the transform of the independent tail is a factor
in each summand.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked Active

set_option maxRecDepth 4096
attribute [local irreducible] frameSuffixes wordsUpTo

variable {H i r q k K a : ℕ}

theorem selectWindow_test (m : ℕ) : ForecastTest (arcWindow m) := by
  intro t
  unfold arcWindow
  split <;> norm_num

theorem selectCore_wait {F : ℕ → ℝ} (hF : ForecastTest F) (hr : r ≤ q)
    (x : ResidueGroup r) :
    core r q x (fun t => (F t : ℂ)) =
      dft r x (fun t => (waitAvg (q - r) F t : ℂ)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  have hb : Bounded (fun t => (F t : ℂ)) := by
    intro t
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF t).1]
    exact (hF t).2
  have hs := (hb.summable_norm r (r+d) x).of_norm
  rw [← (waitAppendEquiv r d).summable_iff] at hs
  rw [core, ← (waitAppendEquiv r d).tsum_eq, dft, core, Nat.add_sub_cancel_left]
  refine hs.tsum_prod.trans ?_
  refine tsum_congr fun u => ?_
  change (∑' v : {v : Word | v.length = d},
      term r x (fun t => (F t : ℂ)) (u.1 ++ v.1)) = _
  conv_rhs => rw [term, waitAvg, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have hu : u.1.length = r := u.2
  rw [term, dyadicRed_off_append, dyadicRed_weight, hu, three_pow_self_residueGroup,
    zero_mul, zero_mul, add_zero, Word.valSum_append, pow_add, mul_inv]
  push_cast
  ring

private theorem selectGeom_sum (hh : H < 4088) (hi : i ≤ 2043) (hq : q = 2044 - i)
    (x : ResidueGroup r) (g : ℕ → ℂ) :
    (∑ v ∈ frameSuffixes H i, ((2 : ℂ)^v.length)⁻¹ *
      fxChar r (-(headResidue r v * x)) * g v.length) =
      ∑' w : {w : Word | w.length = q},
        term r x (fun t => (arcWindow (4088-H) t : ℂ)) w.1 * g w.1.valSum := by
  let V := frameSuffixes H i
  have hn (v : BWord) (hv : v ∈ V) : (bgeom v).length = q := by
    have ho := (mem_frameSuffixes.mp hv).1
    rw [length_bgeom]
    omega
  let enc (v : {v // v ∈ V}) : {w : Word | w.length = q} := ⟨bgeom v.1, hn _ v.2⟩
  have hinj : Function.Injective enc := by
    intro u v h
    have he : bgeom u.1 = bgeom v.1 := congrArg Subtype.val h
    exact Subtype.ext ((bexp_bgeom (mem_frameSuffixes.mp u.2).2.1).symm.trans
      ((congrArg bexp he).trans (bexp_bgeom (mem_frameSuffixes.mp v.2).2.1)))
  rw [tsum_eq_sum (s := V.attach.image enc)]
  · rw [sum_image hinj.injOn, ← sum_attach V (fun v =>
        ((2 : ℂ)^v.length)⁻¹ * fxChar r (-(headResidue r v * x)) * g v.length)]
    refine sum_congr rfl fun v _ => ?_
    obtain ⟨_, hl, ht, hu⟩ := mem_frameSuffixes.mp v.2
    have he : 4088-H ≤ v.1.length ∧ v.1.length < 4088-H+136 := by omega
    simp only [enc, term, head_bgeom, valSum_bgeom hl, arcWindow, ite_eq_left he,
      Complex.ofReal_one, mul_one]
  intro w hw
  have he : ¬(4088-H ≤ w.1.valSum ∧ w.1.valSum < 4088-H+136) := by
    intro hs
    have hd : w.1.length = q := w.2
    have hv : bexp w.1 ∈ V := by
      rw [mem_frameSuffixes, ones_bexp, bexp_length]
      exact ⟨by omega, last_bexp (by omega), by omega, by omega⟩
    exact hw (mem_image.mpr ⟨⟨bexp w.1,hv⟩,mem_attach _ _,Subtype.ext (bgeom_bexp w.1)⟩)
  rw [term, arcWindow, ite_eq_right he, Complex.ofReal_zero, mul_zero, zero_mul]

theorem frameClock_early (hh : H < 4088) (hi : i < a) (ha : a ≤ 2044)
    (x : ResidueGroup (2400 - i)) :
    lawFT (frameClock H i) (3^(2400 - a)*x) =
      dft (a - i) (residueReduction (by omega : a - i ≤ 2400 - i) x)
        (fun t => (waitAvg (2044 - a) (arcWindow (4088-H)) t : ℂ)) := by
  have hr : a - i ≤ 2400 - i := by omega
  let y := residueReduction hr x
  have he := selectGeom_sum (q := 2044 - i) (i := i) hh (by omega) rfl y (fun _ => 1)
  simp only [mul_one] at he
  rw [frameClock, show 2400 - a = 2400 - i-(a - i) by omega,
    selectClock_inside (V := frameSuffixes H i) (by omega : 356+(a - i) ≤ 2400 - i)
      (fun _ hv => frameClock_depth hv), he]
  have h := selectCore_wait (selectWindow_test (4088-H)) (by omega : a - i ≤ 2044 - i) y
  rw [show 2044 - i-(a - i) = 2044 - a by omega] at h
  exact h

private theorem select_tail_factor (ht : k + (q - r) = K) (hK : K ≤ q)
    (hr : r ≤ q) (hk : k ≤ r) (x : ResidueGroup q) (t : ℕ) :
    refLawDft K (3^(q - r) * residueReduction hK (x * 2⁻¹^t)) =
      refLawDft k (residueReduction hk (residueReduction hr x * 2⁻¹^t)) := by
  subst K
  rw [refLawDft_three_pow_mul]
  have he : residueReduction hr x * 2⁻¹^t = residueReduction hr (x * 2⁻¹^t) := by
    rw [map_mul, reduction_inv_two_pow]
  rw [he, ← ZMod.natCast_zmod_val (x * 2⁻¹^t)]
  simp only [residueReduction_natCast]

private theorem selectDelay_sum (hh : H < 4088) (hi : i ≤ 2043)
    (hk : k ≤ r) (he : r - k = 2044 - i) (x : ResidueGroup r) :
    (∑ v ∈ frameSuffixes H i, ((2 : ℂ)^v.length)⁻¹ *
        fxChar r (-(headResidue r v * x)) *
        refLawDft k (residueReduction hk (x * 2⁻¹^v.length))) =
      delayValue hk x (fun t => (arcWindow (4088-H) t : ℂ)) :=
  selectGeom_sum hh hi he x (fun t => refLawDft k (residueReduction hk (x * 2⁻¹^t)))

theorem frameClock_late (hh : H < 4088) (hi : i ≤ 2043) (ha : 2044 < a) (hb : a ≤ 2400)
    (x : ResidueGroup (2400 - i)) :
    lawFT (frameClock H i) (3^(2400 - a)*x) =
      delayValue (by omega : a - 2044 ≤ a - i) (residueReduction (by omega : a - i ≤ 2400 - i) x)
        (fun t => (arcWindow (4088-H) t : ℂ)) := by
  have hr : a - i ≤ 2400 - i := by omega
  have hk : a - 2044 ≤ a - i := by omega
  have hK : 356 ≤ 2400 - i := by omega
  have he : a - 2044+(2400 - i-(a - i)) = 356 := by omega
  rw [frameClock, show 2400 - a = 2400 - i-(a - i) by omega,
    selectClock_reduction (V := frameSuffixes H i) hK hr (fun _ hv => frameClock_depth hv)]
  simp_rw [select_tail_factor he hK hr hk]
  exact selectDelay_sum hh hi hk (by omega) (residueReduction hr x)

end CollatzLocal.Narrow
end
