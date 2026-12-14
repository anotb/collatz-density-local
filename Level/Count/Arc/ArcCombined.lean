module

public import Level.Five.Baby
public import Level.Count.Arc.ArcBase
public import Level.Count.Arc.ArcCells
public import Level.Count.Arc.ArcCircle
public import Level.Count.Arc.ArcLadder
public import Level.Count.Forecast.ForecastWait
public import Level.Count.Selection.SelectSheet
public import Level.Five.PrefixCrestFinal
public import Level.Five.PrefixMarkMax
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The remaining finite tests for the primitive clock transform

Through depth ten, test one centered numerator at a time. From depth
eleven, require one enclosing test for each needed interval and odd
dyadic lift. The same test can cover multiple intervals, depths and lifts.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open CollatzPosDens
noncomputable section

variable {s u b : ℕ} {a : ℤ}

def Tested (s u b : ℕ) (c r : ℝ) : Prop :=
  Nonempty (CellTest s u b c r (arcPrice steepBound 1.0625 s)
    (skipDiscount u * steepBound s))

theorem Tested.discount {c r : ℝ} (h : Tested s u b c r)
    (hb : (2 : ℤ) ^ 17 ∣ a + b * 3 ^ s)
    (ha : |(2 : ℝ) ^ u * a / 3 ^ s - c| ≤ r) :
    DiscountTest steepBound 1.0625 (skipDiscount u) (2 ^ u * (a : ResidueGroup s)) := by
  obtain ⟨T⟩ := h
  have hp (j : ℕ) (_ : j ≤ T.n) : 0 ≤ arcPrice steepBound 1.0625 s j := by
    rw [arcPrice]
    split
    · exact (steep_pos _).le
    · positivity
  have h' : DiscountTest steepBound 1.0625 (skipDiscount u)
      (-(2 ^ u * (a : ResidueGroup s))) := ⟨T.n, T.row, T.start, T.sound hp hb ha⟩
  simpa only [neg_neg] using h'.neg

structure ArcCover : Prop where
  low : ∀ d : ℕ, 1 ≤ d → d ≤ 10 → ∀ v ≤ 277, 0 < skipDiscount v →
    ∀ a : ℤ, 0 < a → Odd a → 2 ^ (v+1) * a ≤ (3 : ℤ)^d →
    IsUnit (a : ResidueGroup d) →
    ∃ b : ℕ, b < 2 ^ 17 ∧ (2 : ℤ) ^ 17 ∣ a + b * 3 ^ d ∧ Tested d v b (2^v * (a : ℝ) / 3 ^ d) 0
  high : ∀ v ≤ 277, 0 < skipDiscount v → ∀ i : ℕ, i < 4096 → ∀ b < 2 ^ 17, Odd b →
    ∀ d : ℕ, 11 ≤ d → d ≤ 176 → (2 : ℕ)^(v+13) ≤ (i+1)*3 ^ d →
      ∃ c r : ℝ, c-r ≤ i / (8192 : ℝ) ∧ ((i : ℝ)+1) / 8192 ≤ c+r ∧ Tested d v b c r

theorem angle_index (ha : 0 < a) (hb : 2 ^ (u+1) * a ≤ (3 : ℤ)^s) :
    ∃ i < 4096, (2 : ℕ)^(u+13) ≤ (i+1)*3 ^ s ∧
      (i : ℝ) / 8192 ≤ (2 : ℝ) ^ u * a / 3 ^ s ∧
      (2 : ℝ) ^ u * a / 3 ^ s ≤ ((i : ℝ)+1) / 8192 := by
  let x := (2 : ℝ) ^ u * a / 3 ^ s
  have hp : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
  have hx : 0 ≤ x := by unfold x; positivity
  have hh : x ≤ 1 / 2 := by
    have h : (2 : ℝ) ^ (u+1) * a ≤ 3 ^ s := by exact_mod_cast hb
    rw [pow_succ] at h
    unfold x
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_right_comm]
    exact h
  let i := min ⌊8192*x⌋₊ 4095
  have hl : (i : ℝ) / 8192 ≤ x := by
    rw [div_le_iff₀ (by norm_num), mul_comm]
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have hu : x ≤ ((i : ℝ)+1) / 8192 := by
    rw [le_div_iff₀ (by norm_num), mul_comm]
    unfold i
    rcases le_total ⌊8192*x⌋₊ 4095 with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one _).le
    rw [min_eq_right h]
    norm_num
    linarith only [hh]
  refine ⟨i, by unfold i; omega, ?_, hl, hu⟩
  unfold x at hu
  rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hu
  have h : (2 : ℝ) ^ u * 8192 ≤ ((i : ℝ)+1) * 3 ^ s :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hp)
      (by norm_num : (0 : ℝ) ≤ 8192)).trans hu
  rw [pow_add, show (2 : ℕ)^13 = 8192 by decide]
  exact_mod_cast h

theorem ArcCover.sparse (h : ArcCover) : SparseRows skipDiscount := by
  intro d hd ht v hv hp a ha ho hb hu
  rcases lt_or_ge d 11 with hl | hl
  · obtain ⟨b, _, hdiv, hc⟩ := h.low d hd (by omega) v hv hp a ha ho hb hu
    exact hc.discount hdiv (by simp)
  obtain ⟨b, hmax, hodd, hdiv⟩ := odd_lift d ho
  obtain ⟨i, hi, hdepth, hlo, hhi⟩ := angle_index ha hb
  obtain ⟨c, r, hleft, hright, hc⟩ := h.high v hv hp i hi b hmax hodd d hl ht hdepth
  exact hc.discount hdiv (abs_le.mpr ⟨by linarith only [hlo,hleft],
    by linarith only [hhi,hright]⟩)

theorem ArcCover.small (h : ArcCover) {z : ℂ} (hz : ‖z‖ = 1) (hc : ‖2-z‖ ≤ 17/16)
    (x : ResidueGroup s) (hx : IsUnit x) : ‖clock z s x‖ ≤ steepBound s := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have he : after z = (2-z)/z := by rw [after, sub_div, div_self hn]
  refine sparse_clock skip_prices h.sparse hz ?_ x hx
  rw [he, norm_div, hz, div_one]
  exact hc.trans (by norm_num)

theorem ArcCover.short_arc (h : ArcCover) {θ : ℝ} (hθ : |θ| ≤ 0.25)
    (x : ResidueGroup s) (hx : IsUnit x) :
    ‖Five.Marked.dft s x (fun n => Complex.exp (Complex.I * θ) ^ n)‖ ≤
      5.65 / localWeight (min 180 (s+4)) :=
  sparse_arc skip_prices h.sparse hθ x hx

end
end CollatzLocal.Narrow
end

/-!
# Integer marked envelopes through depth 800

The scalar ledger uses the already proved marked comparison and rounds
its reciprocal upwards in units of 2⁻⁹⁶.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Five Five.Marked

def arcCeil (x y : ℕ) : ℕ := x / y + if x % y = 0 then 0 else 1

private theorem arcCeil_le (x y : ℕ) (hy : 0 < y) : x ≤ arcCeil x y * y := by
  have h := Nat.div_add_mod x y
  have hmod := Nat.mod_lt x hy
  rw [arcCeil, add_mul, Nat.mul_comm (x/y)]
  split <;> simp only [zero_mul, one_mul] <;> omega

def arcMarked (r : ℕ) : ℕ :=
  if r < 2 then 2^96
  else if r = 2 then arcCeil (66 * 2^96) 100
  else if r = 3 then arcCeil (45 * 2^96) 100
  else if r ≤ 14 then 3 * 2^96 / 10 + 1
  else arcCeil (5 * 2^96 * 40^(min r 205 - 4) * 157^(r-205))
    (13 * 41^(min r 205 - 4) * 158^(r-205))

private theorem inverse_formula {r : ℕ} (hl : 15 ≤ r) (hr : r ≤ 800) :
    1 / Weight.P r =
      (5 * (40 : ℝ)^(min r 205 - 4) * 157^(r-205)) /
      (13 * 41^(min r 205 - 4) * 158^(r-205)) := by
  rcases le_total r 205 with h | h
  · have he : (r : ℝ) - 4 = ((r-4 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 4 ≤ r)]
      norm_num
    rw [Weight.P, Weight.curve_first (by exact_mod_cast h), he, Real.rpow_natCast,
      Swap.t, div_pow, min_eq_left h, Nat.sub_eq_zero_of_le h]
    field_simp
    <;> ring
  have he : (r : ℝ) - 205 = ((r-205 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h]
    norm_num
  have ht : (r : ℝ) ≤ 1158 := by exact_mod_cast (show r ≤ 1158 by omega)
  rw [Weight.P, Weight.curve_middle (by exact_mod_cast h) ht, he, Real.rpow_natCast,
    Weight.mid, Weight.b, Swap.t, div_pow, div_pow, min_eq_right h]
  field_simp
  <;> ring

theorem arcMarked_bound {r : ℕ} (hr : r ≤ 800) :
    Bound r ((arcMarked r : ℝ) / 2^96) := by
  rcases lt_or_ge r 2 with h | h
  · exact (Bound.one r).weaken (by norm_num [arcMarked, h])
  by_cases h2 : r = 2
  · subst r
    exact bound_two.weaken (by norm_num [arcMarked, arcCeil])
  by_cases h3 : r = 3
  · subst r
    exact bound_three.weaken (by norm_num [arcMarked, arcCeil])
  have h4 : 4 ≤ r := by omega
  by_cases h14 : r ≤ 14
  · exact (bound_four.mono h4).weaken
      (by norm_num [arcMarked, not_lt.mpr h, h2, h3, h14])
  apply (inverse_bound h4).weaken
  rw [inverse_formula (by omega) hr, div_le_div_iff₀ (by positivity) (by positivity)]
  have hz : 5 * 2^96 * 40^(min r 205 - 4) * 157^(r-205) ≤
      arcMarked r * (13 * 41^(min r 205 - 4) * 158^(r-205)) := by
    rw [arcMarked, ite_eq_right (not_lt.mpr h), ite_eq_right h2, ite_eq_right h3,
      ite_eq_right h14]
    apply arcCeil_le
    positivity
  have hh : (5 : ℝ) * 2^96 * 40^(min r 205 - 4) * 157^(r-205) ≤
      arcMarked r * (13 * 41^(min r 205 - 4) * 158^(r-205) : ℝ) := by exact_mod_cast hz
  convert hh using 1
  ring

end CollatzLocal.Narrow
end

/-!
# The time law in the clock transform

The mass at time t is the sum of the original geometric weights of the
words ending there. The one-bit recurrence gives both Pascal's formula
and an identity relating adjacent depths.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five.Marked
noncomputable section

def clockMass (h t : ℕ) : ℝ :=
  ∑' w : {w : Word | w.length = h},
    if (w : Word).valSum = t then ((2 : ℝ) ^ (w : Word).valSum)⁻¹ else 0

theorem clockMass_sum (h : ℕ) : HasSum (clockMass h) 1 := by
  let time : {w : Word | w.length = h} → ℕ := fun w => (w : Word).valSum
  have hh := (geometric_total h).tsum_fiberwise time
  convert hh using 1
  funext t
  rw [tsum_subtype (time ⁻¹' {t}) (fun w => ((2 : ℝ) ^ (w : Word).valSum)⁻¹)]
  exact tsum_congr fun w => by simp [Set.indicator, time]

theorem clockMass_nonneg (h t : ℕ) : 0 ≤ clockMass h t := by
  unfold clockMass
  exact tsum_nonneg fun _ => by split <;> positivity

theorem clockMass_le (h t : ℕ) : clockMass h t ≤ 1 :=
  ((clockMass_sum h).summable.le_tsum t (fun j _ => clockMass_nonneg h j)).trans_eq
    (clockMass_sum h).tsum_eq

theorem clockMass_cast (s h t : ℕ) :
    (clockMass h t : ℂ) = core s h 0 (fun n => if n = t then 1 else 0) := by
  rw [clockMass, Complex.ofReal_tsum, core]
  refine tsum_congr fun w => ?_
  by_cases ht : (w : Word).valSum = t <;> simp [term, ht]

@[simp] theorem clockMass_zero (t : ℕ) :
    clockMass 0 t = if 0 = t then 1 else 0 := by
  apply Complex.ofReal_injective
  rw [clockMass_cast 0, core_zero]
  split <;> simp

@[simp] theorem clockMass_start (h : ℕ) : clockMass (h+1) 0 = 0 := by
  have hn (w : {w : Word | w.length = h+1}) : (w : Word).valSum ≠ 0 := by
    have hw : (w : Word).length = h+1 := w.2
    have ht := Word.length_le_valSum (w : Word)
    omega
  simp [clockMass, hn]

theorem clockMass_step (h t : ℕ) :
    2 * clockMass (h+1) (t+1) = clockMass (h+1) t + clockMass h t := by
  have hf : Bounded (fun n => if n = t+1 then 1 else 0) := by
    intro n
    by_cases he : n = t+1 <;> simp [he]
  have hs : shift 1 (fun n => if n = t+1 then 1 else 0) =
      (fun n => if n = t then 1 else 0) := by
    funext n
    simp [shift, Nat.add_comm 1]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_add, clockMass_cast 0,
    clockMass_cast 0, clockMass_cast 0]
  simpa [hs] using cut_step 0 h 0 hf

theorem clockMass_choose (h t : ℕ) :
    clockMass (h+1) (t+1) = (t.choose h : ℝ) / 2 ^ (t+1) := by
  induction t generalizing h with
  | zero =>
    have he := clockMass_step h 0
    cases h <;> simp at he ⊢ <;> linarith
  | succ t ih =>
    have he := clockMass_step h (t+1)
    cases h with
    | zero =>
      rw [ih, Nat.choose_zero_right, clockMass_zero, ite_eq_right (by omega)] at he
      rw [Nat.choose_zero_right, Nat.cast_one, pow_succ]
      rw [Nat.cast_one] at he
      field_simp at he ⊢
      linarith
    | succ h =>
      rw [ih, ih] at he
      rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      field_simp at he ⊢
      linarith

theorem clockMass_count {h : ℕ} (hh : 0 < h) (t : ℕ) :
    2 * h * clockMass (h+1) (t+1) = t * clockMass h t := by
  cases h with
  | zero => omega
  | succ h =>
    cases t with
    | zero => simp [clockMass_choose]
    | succ t =>
      have he : ((t : ℝ)+1) * t.choose h = (t+1).choose (h+1) * ((h : ℝ)+1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq t h
      rw [clockMass_choose, clockMass_choose, pow_succ]
      push_cast
      field_simp
      linarith only [he]

end
end CollatzLocal.Narrow
end

/-!
# Geometric collision probabilities without quadrature

The collision of two independent clock totals at depth h is J_h.
The second-order recurrence follows by summing a pointwise identity.
The boundary term uses only adjacent probability masses.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset Filter Topology
noncomputable section

def collision (h : ℕ) : ℝ := ∑' t, clockMass h t ^ 2

theorem collision_sum (h : ℕ) :
    HasSum (fun t => clockMass h t ^ 2) (collision h) := by
  refine Summable.hasSum ((clockMass_sum h).summable.of_nonneg_of_le
    (fun _ => sq_nonneg _) ?_)
  intro t
  rw [sq]
  exact mul_le_of_le_one_right (clockMass_nonneg _ _) (clockMass_le _ _)

@[simp] theorem collision_zero : collision 0 = 1 := by
  unfold collision
  rw [tsum_eq_single 0]
  · simp
  intro t ht
  simp [Ne.symm ht]

private def potential (h t : ℕ) : ℝ :=
  -3 * h * clockMass (h+1) t ^ 2 + 4 * (h-1 : ℝ) * clockMass h t ^ 2 -
    8 * h * clockMass (h+1) t * clockMass h t

private theorem step_algebra (h p z q r w t : ℝ)
    (hw : 2 * z = p + w) (hr : 2 * q = r + p)
    (hp : 2 * h * q = t * p) (hz : h * q = (t + 1 - h) * z) :
    9*h*q^2 - 5*(2*h-1)*p^2 + (h-1)*w^2 =
      (-3*h*q^2 + 4*(h-1)*z^2 - 8*h*q*z) -
      (-3*h*r^2 + 4*(h-1)*p^2 - 8*h*r*p) := by
  rw [show w = 2*z - p by linarith, show r = 2*q - p by linarith]
  linear_combination -4 * p * hz + 4 * z * hp

private theorem balance {h : ℕ} (hh : 0 < h) (t : ℕ) :
    9 * h * clockMass (h+1) (t+1) ^ 2 -
      5 * (2 * h - 1 : ℝ) * clockMass h t ^ 2 +
      (h-1 : ℝ) * clockMass (h-1) t ^ 2 =
      potential h (t+1) - potential h t := by
  have hw := clockMass_step (h-1) t
  rw [Nat.sub_add_cancel hh] at hw
  have hz : (h : ℝ) * clockMass (h+1) (t+1) =
      ((t : ℝ)+1-h) * clockMass h (t+1) := by
    have h1 := clockMass_count hh (t+1)
    rw [Nat.cast_add, Nat.cast_one] at h1
    linear_combination h1 - (h : ℝ) * clockMass_step h (t+1)
  exact step_algebra _ _ _ _ _ _ _ hw (clockMass_step h t) (clockMass_count hh t) hz

private theorem potential_limit (h : ℕ) : Tendsto (potential h) atTop (𝓝 0) := by
  have hp := (clockMass_sum h).summable.tendsto_atTop_zero
  have hq := (clockMass_sum (h+1)).summable.tendsto_atTop_zero
  have ht := (((hq.pow 2).const_mul (-3 * (h : ℝ))).add
    ((hp.pow 2).const_mul (4 * (h-1 : ℝ)))).sub (((hq.const_mul (8 * (h : ℝ))).mul hp))
  unfold potential
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero] using ht

theorem collision_step {h : ℕ} (hh : 0 < h) :
    9 * h * collision (h+1) =
      5 * (2 * h - 1 : ℝ) * collision h - (h-1 : ℝ) * collision (h-1) := by
  have h0 : clockMass h 0 = 0 := by
    cases h with
    | zero => omega
    | succ h => exact clockMass_start _
  have hf : potential h 0 = 0 := by simp [potential, h0]
  have hq := collision_sum (h+1)
  rw [← hasSum_nat_add_iff' 1, sum_range_one, clockMass_start, zero_pow
    (by decide : 2 ≠ 0), sub_zero] at hq
  have hs := (((hq.mul_left (9 * (h : ℝ))).sub
    ((collision_sum h).mul_left (5 * (2 * h - 1 : ℝ)))).add
    ((collision_sum (h-1)).mul_left (h-1 : ℝ))).tendsto_sum_nat
  simp only [balance hh, sum_range_sub, hf, sub_zero] at hs
  have he := tendsto_nhds_unique hs (potential_limit h)
  linarith only [he]

theorem collision_one : collision 1 = 1 / 3 := by
  have hs := collision_sum 1
  rw [← hasSum_nat_add_iff' 1, sum_range_one, clockMass_start, zero_pow
    (by decide : 2 ≠ 0), sub_zero] at hs
  have he : (fun t : ℕ => 4 * clockMass 1 (t+1)^2) =
      (fun t : ℕ => clockMass 1 t^2 + clockMass 0 t^2) := by
    funext t
    have h := clockMass_step 0 t
    rw [show 0 + 1 = 1 by decide] at h
    have hc : clockMass 1 t * clockMass 0 t = 0 := by cases t <;> simp
    linear_combination (2 * clockMass 1 (t+1) + (clockMass 1 t + clockMass 0 t)) * h + 2*hc
  have h := hs.mul_left (4 : ℝ)
  rw [he] at h
  have hu := h.unique ((collision_sum 1).add (collision_sum 0))
  rw [collision_zero] at hu
  linarith only [hu]

end
end CollatzLocal.Narrow
end

/-!
# Discrete Fourier inversion with a growing period

Average on all roots of unity of a given order. A pair of time indices
contributes precisely when they agree modulo the order. Absolute
summability allows the order to tend to infinity.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset Filter Topology
open scoped ComplexConjugate
noncomputable section

def rootAvg (n : ℕ) (F : ℂ → ℂ) : ℂ :=
  ((n : ℂ)+1)⁻¹ * ∑ x : ZMod (n+1), F (ZMod.stdAddChar x)

theorem root_pair (n k l : ℕ) (a : ℂ) :
    rootAvg n (fun z => a * (z ^ k * conj (z ^ l))) =
      if (k : ZMod (n+1)) = l then a else 0 := by
  have h (x : ZMod (n+1)) :
      ZMod.stdAddChar x ^ k * conj (ZMod.stdAddChar x ^ l) =
        ZMod.stdAddChar (x * ((k : ZMod (n+1)) - (l : ZMod (n+1)))) := by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    congr 1
    ring
  simp only [rootAvg, h, ← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),
    sub_eq_zero, ZMod.card]
  split
  · have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    rw [Nat.cast_succ, mul_comm]
  · simp

variable {I J : Type*}

theorem root_limit {a : I → ℂ} {k l : I → ℕ} {F : ℂ → ℂ}
    (ha : Summable fun i => ‖a i‖)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i => a i * (z ^ k i * conj (z ^ l i))) (F z)) :
    Tendsto (fun n => rootAvg n F) atTop (𝓝 (∑' i, if k i = l i then a i else 0)) := by
  let g (n : ℕ) (i : I) : ℂ := if (k i : ZMod (n+1)) = l i then a i else 0
  have hg (n : ℕ) : HasSum (g n) (rootAvg n F) := by
    have h : HasSum (fun i => ∑ x : ZMod (n+1), a i *
        (ZMod.stdAddChar x ^ k i * conj (ZMod.stdAddChar x ^ l i)))
        (∑ x : ZMod (n+1), F (ZMod.stdAddChar x)) :=
      hasSum_sum fun x _ => hf _ (AddChar.norm_apply _ x)
    have he : g n = fun i => rootAvg n (fun z => a i * (z^k i * conj (z^l i))) := by
      funext i
      exact (root_pair n (k i) (l i) (a i)).symm
    rw [he]
    exact h.mul_left _
  simp_rw [← (hg _).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (f := g) ha (fun i => ?_) ?_
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max (k i) (l i))] with n hn
    have he : ((k i : ZMod (n+1)) = l i) ↔ k i = l i := by
      constructor
      · intro h
        have hx := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (by omega : k i < n+1),
          ZMod.val_natCast_of_lt (by omega : l i < n+1)] at hx
      · exact fun h => by rw [h]
    simp [g, he]
  · exact Eventually.of_forall fun n i => by unfold g; split <;> simp

/-- An absolutely convergent expansion on the unit circle with integer times. -/
structure TimeSeries (a : I → ℂ) (k : I → ℕ) (F : ℂ → ℂ) : Prop where
  norm : Summable fun i => ‖a i‖
  value : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i => a i * z ^ k i) (F z)

variable {a : I → ℂ} {k : I → ℕ} {F : ℂ → ℂ}
variable {b : J → ℂ} {l : J → ℕ} {G : ℂ → ℂ}

theorem TimeSeries.mul (hf : TimeSeries a k F) (hg : TimeSeries b l G) :
    TimeSeries (fun p : I × J => a p.1 * b p.2) (fun p => k p.1 + l p.2)
      (fun z => F z * G z) := by
  refine ⟨hf.norm.mul_norm hg.norm, ?_⟩
  intro z hz
  have h1 := hf.value z hz
  have h2 := hg.value z hz
  have h := h1.mul h2 (summable_mul_of_summable_norm h1.summable.norm h2.summable.norm)
  simp_rw [pow_add]
  simpa only [mul_mul_mul_comm (a _) (_ ^ _) (b _) (_ ^ _)] using h

set_option maxHeartbeats 500000 in
theorem TimeSeries.pair (hf : TimeSeries a k F) (hg : TimeSeries b l G) :
    Tendsto (fun n => rootAvg n (fun z => F z * conj (G z))) atTop
      (𝓝 (∑' p : I × J, if k p.1 = l p.2 then a p.1 * conj (b p.2) else 0)) := by
  have hc : Summable fun j => ‖conj (b j)‖ := by simpa using hg.norm
  refine root_limit (k := fun p : I × J => k p.1) (l := fun p => l p.2)
    (hf.norm.mul_norm hc) ?_
  intro z hz
  have h1 := hf.value z hz
  have h2 := Complex.hasSum_conj'.mpr (hg.value z hz)
  have h := h1.mul h2 (summable_mul_of_summable_norm h1.summable.norm h2.summable.norm)
  convert h using 1
  funext p
  rw [map_mul]
  ring

end
end CollatzLocal.Narrow
end

/-!
# Energy and finite intervals on roots of unity

The limit of the mean squared modulus is the sum of squared coefficient
norms. Pairing with 136 consecutive powers selects precisely the desired
time interval.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset Filter Topology
open scoped ComplexConjugate
noncomputable section

variable {I J : Type*} {a : I → ℂ} {k : I → ℕ} {F : ℂ → ℂ}
variable {b : J → ℂ} {l : J → ℕ} {G : ℂ → ℂ}

def rootMean (n : ℕ) (f : ℂ → ℝ) : ℝ :=
  ((n : ℝ)+1)⁻¹ * ∑ x : ZMod (n+1), f (ZMod.stdAddChar x)

def rootEnergy (n : ℕ) (F : ℂ → ℂ) : ℝ :=
  rootMean n (fun z => ‖F z‖^2)

theorem rootEnergy_eq (n : ℕ) (F : ℂ → ℂ) :
    rootAvg n (fun z => F z * conj (F z)) = (rootEnergy n F : ℂ) := by
  rw [rootAvg, rootEnergy, rootMean]
  push_cast
  simp_rw [← Complex.mul_conj']

theorem root_cauchy (n : ℕ) (F G : ℂ → ℂ) :
    rootMean n (fun z => ‖F z‖ * ‖G z‖) ≤
      Real.sqrt (rootEnergy n F * rootEnergy n G) := by
  apply Real.le_sqrt_of_sq_le
  unfold rootEnergy rootMean
  rw [mul_pow, sq ((n : ℝ)+1)⁻¹, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ
    (fun x : ZMod (n+1) => ‖F (ZMod.stdAddChar x)‖)
    (fun x : ZMod (n+1) => ‖G (ZMod.stdAddChar x)‖)) (by positivity)

theorem TimeSeries.pair_iterated (hf : TimeSeries a k F) (hg : TimeSeries b l G) :
    Tendsto (fun n => rootAvg n (fun z => F z * conj (G z))) atTop
      (𝓝 (∑' i, ∑' j, if k i = l j then a i * conj (b j) else 0)) := by
  have hc : Summable fun j => ‖conj (b j)‖ := by simpa using hg.norm
  have hs : Summable (fun p : I × J =>
      if k p.1 = l p.2 then a p.1 * conj (b p.2) else 0) := by
    refine (hf.norm.mul_norm hc).of_norm_bounded ?_
    intro p
    split <;> simp <;> positivity
  rw [← hs.tsum_prod]
  exact hf.pair hg

theorem TimeSeries.parseval (hf : TimeSeries a k F) (hk : Function.Injective k) :
    Tendsto (fun n => rootEnergy n F) atTop (𝓝 (∑' i, ‖a i‖^2)) := by
  have h := hf.pair_iterated hf
  have he (i : I) : (∑' j, if k i = k j then a i * conj (a j) else 0) =
      ((‖a i‖^2 : ℝ) : ℂ) := by
    rw [tsum_eq_single i]
    · simp [Complex.mul_conj']
    intro j hj
    exact ite_eq_right (fun e => hj (hk e).symm)
  simp_rw [he, ← Complex.ofReal_tsum, rootEnergy_eq] at h
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp h

theorem window_series (m : ℕ) :
    TimeSeries (fun _ : Fin 136 => 1) (fun j => m + (j : ℕ)) (windowChar m) := by
  refine ⟨(hasSum_fintype _).summable, ?_⟩
  intro z _
  rw [windowChar, ← Fin.sum_univ_eq_sum_range]
  simpa only [one_mul] using
    (hasSum_fintype (fun j : Fin 136 => (1 : ℂ) * z ^ (m + (j : ℕ))))

theorem window_energy (m : ℕ) :
    Tendsto (fun n => rootEnergy n (windowChar m)) atTop (𝓝 136) := by
  have hinj : Function.Injective (fun j : Fin 136 => m + (j : ℕ)) :=
    fun _ _ h => Fin.ext (Nat.add_left_cancel h)
  simpa [tsum_fintype] using (window_series m).parseval hinj

theorem TimeSeries.window (hf : TimeSeries a k F) (m : ℕ) :
    Tendsto (fun n => rootAvg n (fun z => F z * conj (windowChar m z))) atTop
      (𝓝 (∑' i, if m ≤ k i ∧ k i < m+136 then a i else 0)) := by
  have h := hf.pair_iterated (window_series m)
  have he (i : I) : (∑' j : Fin 136,
      if k i = m + (j : ℕ) then a i * conj (1 : ℂ) else 0) =
      if m ≤ k i ∧ k i < m+136 then a i else 0 := by
    split
    next hi =>
      let j : Fin 136 := ⟨k i - m, by omega⟩
      rw [tsum_eq_single j]
      · simp [j, Nat.add_sub_of_le hi.1]
      intro t ht
      apply ite_eq_right
      intro e
      exact ht (Fin.ext (show (t : ℕ) = k i - m by omega))
    next hi =>
      have hz (j : Fin 136) : (if k i = m + (j : ℕ) then a i * conj (1 : ℂ) else 0) =
          0 := ite_eq_right (by omega)
      simp only [hz, tsum_zero]
  simpa only [he] using h

end
end CollatzLocal.Narrow
end

/-!
# A single time-arc estimate for a delayed clock window

Pair the joint transform at depth s with the transform of h additional
geometric waits. The finite Fourier average selects a window of width
136 in the limit. On the small arc use the primitive bound and Cauchy.
Outside the arc retain eight pairs of geometric factors for Parseval.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset Filter Topology CollatzPosDens Five.Marked
open scoped ComplexConjugate
noncomputable section

variable {s h : ℕ} {C M : ℝ}

theorem clock_series (x : ResidueGroup s) :
    TimeSeries (slice s x) id (fun z => clock z s x) :=
  ⟨summable_norm_slice s x, fun _ hz => slice_series s x (mark_bounded hz)⟩

theorem wait_series (h : ℕ) :
    TimeSeries (fun t => (clockMass h t : ℂ)) id (waitChar h) := by
  have he : (fun t => (clockMass h t : ℂ)) = slice h 0 := by
    funext t
    exact clockMass_cast h h t
  rw [he]
  refine ⟨summable_norm_slice h 0, ?_⟩
  intro z hz
  rw [← waitChar_eq hz]
  exact (clock_series (0 : ResidueGroup h)).value z hz

theorem wait_energy (h : ℕ) :
    Tendsto (fun n => rootEnergy n (waitChar h)) atTop (𝓝 (collision h)) := by
  have he (i : ℕ) : ‖(clockMass h i : ℂ)‖ = clockMass h i := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (clockMass_nonneg _ _)]
  simpa only [he, collision] using (wait_series h).parseval Function.injective_id

def delayedMass (h m t : ℕ) : ℝ :=
  ∑' u, if m ≤ t+u ∧ t+u < m+136 then clockMass h u else 0

theorem delayed_range (h m t : ℕ) : 0 ≤ delayedMass h m t ∧ delayedMass h m t ≤ 1 := by
  have hn (u : ℕ) : 0 ≤ (if m ≤ t+u ∧ t+u < m+136 then clockMass h u else 0) :=
    by split; exacts [clockMass_nonneg _ _, le_rfl]
  have hl (u : ℕ) : (if m ≤ t+u ∧ t+u < m+136 then clockMass h u else 0) ≤ clockMass h u :=
    by split; exacts [le_rfl, clockMass_nonneg _ _]
  have hs := (clockMass_sum h).summable
  exact ⟨tsum_nonneg hn,
    ((hs.of_nonneg_of_le hn hl).tsum_le_tsum hl hs).trans_eq (clockMass_sum h).tsum_eq⟩

theorem delayed_bounded (h m : ℕ) :
    Bounded (fun t => (delayedMass h m t : ℂ)) := by
  intro t
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (delayed_range h m t).1]
  exact (delayed_range h m t).2

theorem delayed_limit (x : ResidueGroup s) (h m : ℕ) :
    Tendsto (fun n => rootAvg n
      (fun z => clock z s x * waitChar h z * conj (windowChar m z))) atTop
      (𝓝 (dft s x (fun t => (delayedMass h m t : ℂ)))) := by
  have hh := (clock_series x).mul (wait_series h)
  have ht := hh.window m
  have hs : Summable (fun p : ℕ × ℕ =>
      if m ≤ p.1+p.2 ∧ p.1+p.2 < m+136 then
        slice s x p.1 * (clockMass h p.2 : ℂ) else 0) := by
    refine hh.norm.of_norm_bounded ?_
    intro p
    split <;> simp <;> positivity
  rw [← (slice_series _ _ (delayed_bounded h m)).tsum_eq]
  have he : (∑' p : ℕ × ℕ, if m ≤ p.1+p.2 ∧ p.1+p.2 < m+136 then
      slice s x p.1 * (clockMass h p.2 : ℂ) else 0) =
      ∑' t, slice s x t * (delayedMass h m t : ℂ) := by
    rw [hs.tsum_prod]
    refine tsum_congr fun t => ?_
    rw [delayedMass, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun u => ?_
    split <;> simp
  rw [← he]
  exact ht

theorem root_bound (n : ℕ) (F G H W : ℂ → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hf : ∀ z : ℂ, ‖z‖ = 1 →
      ‖F z‖ ≤ a * (‖G z‖ * ‖H z‖) + b * ‖W z‖^2) :
    ‖rootAvg n F‖ ≤ a * Real.sqrt (rootEnergy n G * rootEnergy n H) +
      b * rootEnergy n W := by
  have hn : ‖(n : ℂ)+1‖ = (n : ℝ)+1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (root_cauchy n G H) ha) le_rfl)
  rw [rootAvg, norm_mul, norm_inv, hn, rootEnergy, rootMean, rootMean]
  rw [mul_left_comm a, mul_left_comm b, ← mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  exact sum_le_sum fun x _ => hf _ (AddChar.norm_apply _ x)

theorem delayed_bound {x : ResidueGroup s} (hh : 16 ≤ h)
    (hc : 0 ≤ C)
    (hsmall : ∀ z : ℂ, ‖z‖ = 1 → ‖2-z‖ ≤ 17/16 → ‖clock z s x‖ ≤ C)
    (hall : ∀ z : ℂ, ‖z‖ = 1 → ‖clock z s x‖ ≤ M)
    (m : ℕ) :
    ‖dft s x (fun t => (delayedMass h m t : ℂ))‖ ≤
      C * Real.sqrt (collision h * 136) +
      (M * 8 * (100/106 : ℝ)^(h-16)) * collision 8 := by
  have ht := (((wait_energy h).mul (window_energy m)).sqrt.const_mul C).add
    ((wait_energy 8).const_mul (M * 8 * (100/106 : ℝ)^(h-16)))
  refine le_of_tendsto_of_tendsto (delayed_limit x h m).norm ht
    (Eventually.of_forall fun n => ?_)
  refine root_bound n _ (waitChar h) (windowChar m) (waitChar 8) hc ?_
  intro z hz
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact arc_pointwise hh hz hc (norm_nonneg _) (hall z hz) (hsmall z hz) m

theorem collision_eight : collision 8 = 1067925/14348907 := by
  have h1 := collision_step (h := 1) (by decide)
  have h2 := collision_step (h := 2) (by decide)
  have h3 := collision_step (h := 3) (by decide)
  have h4 := collision_step (h := 4) (by decide)
  have h5 := collision_step (h := 5) (by decide)
  have h6 := collision_step (h := 6) (by decide)
  have h7 := collision_step (h := 7) (by decide)
  norm_num [collision_one, collision_zero] at h1 h2 h3 h4 h5 h6 h7
  linarith only [h1,h2,h3,h4,h5,h6,h7]

theorem delayed_price {x : ResidueGroup s} (hh : 16 ≤ h) (hx : IsUnit x)
    (hc : 0 ≤ C)
    (hsmall : ∀ z : ℂ, ‖z‖ = 1 → ‖2-z‖ ≤ 17/16 → ‖clock z s x‖ ≤ C)
    (hm : Bound s M) (m : ℕ) :
    ‖dft s x (fun t => (delayedMass h m t : ℂ))‖ ≤
      C * Real.sqrt (136 * collision h) + M * (1.75 * (100/106 : ℝ)^h) := by
  have hg (z : ℂ) (hz : ‖z‖ = 1) : ‖clock z s x‖ ≤ M := hm x hx _ (mark_bounded hz)
  have hM := (norm_nonneg _).trans (hg 1 norm_one)
  refine (delayed_bound hh hc hsmall hg m).trans (add_le_add ?_ ?_)
  · rw [mul_comm (collision h)]
  have hl : 8 * collision 8 ≤ 1.75 * (100/106 : ℝ)^16 := by rw [collision_eight]; norm_num
  have he : (100/106 : ℝ)^h = (100/106 : ℝ)^(h-16) * (100/106 : ℝ)^16 := by
    rw [← pow_add, Nat.sub_add_cancel hh]
  rw [he]
  convert mul_le_mul_of_nonneg_left hl
    (mul_nonneg hM (by positivity : (0 : ℝ) ≤ (100/106 : ℝ)^(h-16))) using 1 <;> ring

end
end CollatzLocal.Narrow
end

/-!
# Exact clock energy and tail budgets at the 45 band endpoints

The two columns are in units of 2⁻⁹⁶. The recurrence runs once over
the depths up to 1434, checking a proposed integer quotient by
multiplication at every step.
-/

@[expose] public section
namespace CollatzLocal.Narrow

def arcRoot (j : ℕ) : ℕ :=
  ([67067685822866188389089672521, 67208813646595844987567518199,
    67351438929116782226000791178, 67495590515650117276630068548,
    67690218257149330325514965115, 67887684872972165714501916366,
    68088065778762535774016569584, 68291439318626341767848382074,
    68523913190051299623233593652, 68760398604456956381176898002,
    69001021908472460910694640144, 69245915278403368662947219596,
    69495217077049285663479137276, 69777565967677283554935956329,
    70065745422166840942573541912, 70330273949116145455735341589,
    70599872666870012643568503896, 70874719225765454007587093261,
    71218042724250365548890600025, 71602261910017987989192781237,
    71997074264906765454590030899, 72403017371671892031535829429,
    72873729342825311420690665167, 73415209694583438310889056783,
    73977424543971480676368128597, 74561848293552880364697231869,
    75170111738179308932726836034, 75804024491503956810778258511,
    76692656524346885591597310746, 77635945434035966444836566364,
    78901719007052098768406022713, 80567962896035435811078449672,
    82757816634772452380896433212, 85675309001019675895741466966,
    90193260934208804022502308866, 96227611408659799147280361566,
    104496994789380833542977886229, 115456247903353244672054062102,
    136639071565233087549267066293, 159160649734695316051742298282] : List ℕ)[j]?.getD (136 * 2^96)

def arcLate (j : ℕ) : ℕ :=
  ([1, 1, 1,
    1, 1, 1,
    1, 1, 1,
    1, 1, 1,
    1, 1, 1,
    1, 1, 2,
    4, 17, 65,
    263, 1266, 7268,
    41739, 239724, 1376849,
    7907917, 81338597, 836625863,
    15410777463, 508365962748, 30032192120619,
    3177285601846502, 1078059624627093817, 365787876788817065715,
    92744146275676099442568, 9811959094885620295967881, 1038065960449284487774884027,
    9502717754817583973236441524] : List ℕ)[j]?.getD (136 * 2^96)

def arcLength (j : ℕ) : ℕ := 2044 - (cut600 (j + 1) + 41)

private def tape : List (ℕ × ℕ) :=
  [(0,arcRoot 40), (46,arcRoot 39), (84,arcRoot 38), (164,arcRoot 37),
    (244,arcRoot 36), (339,arcRoot 35), (439,arcRoot 34), (539,arcRoot 33),
    (619,arcRoot 32), (689,arcRoot 31), (749,arcRoot 30), (799,arcRoot 29),
    (839,arcRoot 28), (879,arcRoot 27), (909,arcRoot 26), (939,arcRoot 25),
    (969,arcRoot 24), (999,arcRoot 23), (1029,arcRoot 22), (1056,arcRoot 21),
    (1080,arcRoot 20), (1104,arcRoot 19), (1128,arcRoot 18), (1150,arcRoot 17),
    (1168,arcRoot 16), (1186,arcRoot 15), (1204,arcRoot 14), (1224,arcRoot 13),
    (1244,arcRoot 12), (1262,arcRoot 11), (1280,arcRoot 10), (1298,arcRoot 9),
    (1316,arcRoot 8), (1334,arcRoot 7), (1350,arcRoot 6), (1366,arcRoot 5),
    (1382,arcRoot 4), (1398,arcRoot 3), (1410,arcRoot 2), (1422,arcRoot 1),
    (1434,arcRoot 0)]

private def nextNum (h x y : ℕ) : ℕ := (5 * (2*h+1) * y - 9*h*x) / (h+1)

private def energyCheck : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, rows => rows.isEmpty
  | _ + 1, _, _, _, [] => true
  | k + 1, h, x, y, (i,b) :: rows =>
    let z := nextNum h x y
    decide ((h+1)*z + 9*h*x = 5 * (2*h+1) * y) &&
      if i = h then
        decide (136*x*(2^96)^2 ≤ 9^h*b^2) && energyCheck k (h+1) y z rows
      else energyCheck k (h+1) y z ((i,b)::rows)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2000000 in
private theorem energy_checked : energyCheck 1435 0 1 3 tape = true := by decide +kernel

private theorem arcListed : ∀ j < 45, (arcLength j, arcRoot j) ∈ tape := by decide +kernel

private theorem tail_checked : ∀ j < 45,
    7 * 100 ^ arcLength j * 2^96 ≤ 4 * 106 ^ arcLength j * arcLate j := by decide +kernel

structure CollisionLaw (J : ℕ → ℝ) : Prop where
  start : J 0 = 1
  first : J 1 = 1/3
  step : ∀ h : ℕ, 9 * (h+1 : ℝ) * J (h+2) =
    5 * (2*h+1 : ℝ) * J (h+1) - h * J h

private theorem num_step {J : ℕ → ℝ} (hj : CollisionLaw J) {h x y z : ℕ}
    (hx : (x : ℝ) = 9^h * J h) (hy : (y : ℝ) = 9^(h+1) * J (h+1))
    (he : (h+1)*z + 9*h*x = 5 * (2*h+1) * y) :
    (z : ℝ) = 9^(h+2) * J (h+2) := by
  have h' : ((h : ℝ)+1)*z + 9*h*x = 5 * (2*h+1 : ℝ) * y := by exact_mod_cast he
  rw [hx, hy] at h'
  apply mul_left_cancel₀ (by positivity : (h : ℝ) + 1 ≠ 0)
  rw [show h+2 = (h+1)+1 by rfl, pow_succ _ (h+1), pow_succ _ h]
  rw [pow_succ] at h'
  linear_combination h' - 9^h * 9 * hj.step h

private theorem energyCheck_sound {J : ℕ → ℝ} (hj : CollisionLaw J) (k h x y : ℕ)
    (rows : List (ℕ × ℕ)) (hx : (x : ℝ) = 9^h * J h)
    (hy : (y : ℝ) = 9^(h+1) * J (h+1))
    (ok : energyCheck k h x y rows = true)
    {i b : ℕ} (hi : (i,b) ∈ rows) : J i * 136 ≤ ((b : ℝ) / 2^96)^2 := by
  induction k generalizing h x y rows with
  | zero =>
    cases rows <;> simp [energyCheck] at ok hi
  | succ k ih =>
    rcases rows with _ | ⟨⟨u,v⟩,rows⟩
    · simp at hi
    rw [energyCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hz := num_step hj hx hy ok.1
    have htail := ih (h+1) y (nextNum h x y)
    rcases ok with ⟨_, ok⟩
    split at ok
    next hu =>
      rw [Bool.and_eq_true, decide_eq_true_eq] at ok
      rcases List.mem_cons.mp hi with he | hi
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        subst h
        have hc : (136 : ℝ) * x * (2^96)^2 ≤ 9^i * (b : ℝ)^2 := by exact_mod_cast ok.1
        rw [hx] at hc
        rw [div_pow, le_div_iff₀ (by positivity)]
        apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 9^i)
        convert hc using 1 <;> ring
      exact htail rows hy hz ok.2 hi
    next => exact htail _ hy hz ok hi

theorem CollisionLaw.root {J : ℕ → ℝ} (hj : CollisionLaw J) {j : ℕ} (hj' : j < 45) :
    J (arcLength j) * 136 ≤ ((arcRoot j : ℝ) / 2^96)^2 :=
  energyCheck_sound hj 1435 0 1 3 tape (by norm_num [hj.start]) (by norm_num [hj.first])
    energy_checked (arcListed j hj')

theorem arcLate_bound {j : ℕ} (hj : j < 45) :
    (1.75 : ℝ) * (100/106)^arcLength j ≤ (arcLate j : ℝ) / 2^96 := by
  have h : (7 : ℝ) * 100 ^ arcLength j * 2^96 ≤ 4 * 106 ^ arcLength j * arcLate j := by
    exact_mod_cast tail_checked j hj
  rw [div_pow]
  field_simp
  linarith only [h]

end CollatzLocal.Narrow
end

/-!
# Applying the integer budgets to a geometric collision

A later observation has no larger collision probability. Thus the same
endpoint bound applies to every conductor in the band.
-/

@[expose] public section
namespace CollatzLocal.Narrow
noncomputable section

theorem collision_law : CollisionLaw collision := by
  refine ⟨collision_zero, collision_one, ?_⟩
  intro h
  have he := collision_step (h := h+1) (by omega)
  rw [Nat.add_sub_cancel, Nat.cast_succ] at he
  convert he using 1 <;> ring

theorem collision_antitone : Antitone collision := by
  apply antitone_nat_of_succ_le
  intro h
  have hs := collision_sum (h+1)
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, clockMass_start, zero_pow
    (by decide : 2 ≠ 0), sub_zero] at hs
  have ht := ((collision_sum (h+1)).add (collision_sum h)).mul_left (1/2)
  have he : ∀ t : ℕ, clockMass (h+1) (t+1) ^ 2 ≤
      (1/2) * (clockMass (h+1) t ^ 2 + clockMass h t ^ 2) := by
    intro t
    have hh := congrArg (fun x : ℝ => x ^ 2) (clockMass_step h t)
    nlinarith only [hh, sq_nonneg (clockMass (h+1) t - clockMass h t)]
  have hu := hs.summable.tsum_le_tsum he ht.summable
  rw [hs.tsum_eq, ht.tsum_eq] at hu
  linarith only [hu]

theorem arcRoot_bound {j : ℕ} (hj : j < 45) :
    collision (2044 - (cut600 (j + 1) + 41)) * 136 ≤ ((arcRoot j : ℝ) / 2^96)^2 :=
  collision_law.root hj

theorem arcRoot_sqrt {j h : ℕ} (hj : j < 45) (hh : arcLength j ≤ h) :
    Real.sqrt (136 * collision h) ≤ (arcRoot j : ℝ) / 2^96 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (collision_antitone hh)
    (by norm_num : (0 : ℝ) ≤ 136)).trans (arcRoot_bound hj)

theorem arcLate_all {j h : ℕ} (hj : j < 45) (hh : arcLength j ≤ h) :
    (1.75 : ℝ) * (100/106)^h ≤ (arcLate j : ℝ) / 2^96 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 100/106)
    (by norm_num) hh) (by norm_num : (0 : ℝ) ≤ 1.75)).trans (arcLate_bound hj)

theorem arcLength_gap : ∀ j < 45, arcLength j = 0 ∨ 16 ≤ arcLength j := by decide +kernel

end
end CollatzLocal.Narrow
end

/-!
# Residual clock price up to conductor 2044

Use the clock interval at the offset left by the head. The delay is the
number of geometric waits after the primitive character ends.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open CollatzPosDens Five.Marked
noncomputable section

variable {r s h j : ℕ} {M U : ℝ}

def arcWindow (m t : ℕ) : ℝ :=
  if m ≤ t ∧ t < m+136 then 1 else 0

theorem delayedMass_eq (h m t : ℕ) : delayedMass h m t = waitAvg h (arcWindow m) t := by
  let time : {w : Word | w.length = h} → ℕ := fun w => (w : Word).valSum
  have hf : ForecastTest (arcWindow m) := by
    intro v
    unfold arcWindow
    split <;> norm_num
  have hs := (hf.summable h t).hasSum.tsum_fiberwise time
  rw [waitAvg, ← hs.tsum_eq, delayedMass]
  refine tsum_congr fun u => ?_
  rw [tsum_subtype (time ⁻¹' {u}) (fun w =>
    ((2 : ℝ) ^ (w : Word).valSum)⁻¹ * arcWindow m (t + w.1.valSum))]
  split
  next hu =>
    refine tsum_congr fun w => ?_
    by_cases he : (w : Word).valSum = u
    · simp [Set.indicator, time, arcWindow, he, hu]
    · simp [Set.indicator, time, he]
  next hu =>
    have he (w : {w : Word | w.length = h}) :
        (time ⁻¹' {u}).indicator (fun v =>
          ((2 : ℝ) ^ (v : Word).valSum)⁻¹ * arcWindow m (t + v.1.valSum)) w = 0 := by
      by_cases hv : (w : Word).valSum = u
      · simp [Set.indicator, time, arcWindow, hv, hu]
      · simp [Set.indicator, time, hv]
    simp only [he, tsum_zero]

theorem window_half {x : ResidueGroup s} (hx : IsUnit x)
    (hM : Bound s M) (hU : ‖refLawDft s x‖ ≤ U) (h m : ℕ) :
    ‖dft s x (fun t => (delayedMass h m t : ℂ))‖ ≤ (M + U) / 2 := by
  let f (t : ℕ) : ℂ := ((2 * delayedMass h m t - 1 : ℝ) : ℂ)
  have hf : Bounded f := by
    intro t
    unfold f
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨hl, hu⟩ := delayed_range h m t
    constructor <;> linarith
  have h1 : Bounded (fun _ => 1) := fun _ => by simp
  have he : 2 * dft s x (fun t => (delayedMass h m t : ℂ)) =
      dft s x f + refLawDft s x := by
    rw [← dft_one]
    unfold dft core
    rw [← tsum_mul_left, ← ((hf.summable_norm s s x).of_norm).tsum_add
      (h1.summable_norm s s x).of_norm]
    refine tsum_congr fun w => ?_
    unfold term f
    push_cast
    ring
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm,
    ← Complex.norm_ofNat (n := 2), ← norm_mul, he]
  exact (norm_add_le _ _).trans (add_le_add (hM x hx f hf) hU)

theorem unmarked_mono (hrs : r ≤ s)
    (hU : ∀ y : ResidueGroup r, IsUnit y → ‖refLawDft r y‖ ≤ U)
    (x : ResidueGroup s) (hx : IsUnit x) : ‖refLawDft s x‖ ≤ U := by
  have hu (y : ResidueGroup r) (hy : IsUnit y) : ‖clock 1 r y‖ ≤ U := by
    simpa [clock, dft_one] using hU y hy
  simpa [clock, dft_one] using clock_mono norm_one hu hrs x hx

theorem ArcCover.band_price (H : ArcCover) (hj : j < 45) (hh : arcLength j ≤ h)
    (hrs : r ≤ s) (hm : Bound r M)
    (hu : ∀ y : ResidueGroup r, IsUnit y → ‖refLawDft r y‖ ≤ U)
    (x : ResidueGroup s) (hx : IsUnit x) (m : ℕ) :
    ‖dft s x (fun t => (waitAvg h (arcWindow m) t : ℂ))‖ ≤
      min ((M + U)/2) (((arcRoot j : ℝ)/2^96) * steepBound r +
        ((arcLate j : ℝ)/2^96) * M) := by
  have hM := hm.mono hrs
  have hmn := (norm_nonneg _).trans (hM x hx _ (delayed_bounded h m))
  simp_rw [← delayedMass_eq]
  refine le_min (window_half hx hM (unmarked_mono hrs hu x hx) h m) ?_
  rcases lt_or_ge h 16 with ht | ht
  · have h0 := (arcLength_gap j hj).resolve_right (by omega)
    have hlate : 1 ≤ (arcLate j : ℝ) / 2^96 := by
      have hl := arcLate_bound hj
      rw [h0, pow_zero, mul_one] at hl
      exact le_trans (by norm_num) hl
    refine (hM x hx _ (delayed_bounded h m)).trans
      (le_add_of_nonneg_of_le ?_ (le_mul_of_one_le_left hmn hlate))
    exact mul_nonneg (by positivity) (steep_pos _).le
  have hsmall (z : ℂ) (hz : ‖z‖ = 1) (hc : ‖2-z‖ ≤ 17/16) :
      ‖clock z s x‖ ≤ steepBound r := clock_mono hz (H.small hz hc) hrs x hx
  refine (delayed_price ht hx (steep_pos r).le hsmall hM m).trans (add_le_add ?_ ?_)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (arcRoot_sqrt hj hh) (steep_pos _).le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (arcLate_all hj hh) hmn

end
end CollatzLocal.Narrow
end
