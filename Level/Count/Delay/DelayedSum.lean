module

public import Level.Count.Delay.DelayedSumCode

/-!
# Packed dot products and simultaneous peak tests

A single multiplication by the reversed price list bounds the sum.
The field is wide enough to accommodate the contribution from all
lower-order digits, even without assuming those digits vanish.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window.Audit
open Diagonal Finset

variable {n x y d k a j : ℕ}

private theorem align (f : ℕ → ℕ) (y : ℕ) (hn : n ≤ k) :
    let A := vec B (n + 1) f * y / B^k
    let U := ∑ i ∈ range (n + 1), f i * (y / B^(k - i))
    U ≤ A ∧ A ≤ U + ∑ i ∈ range (n + 1), f i := by
  have hp : 0 < B^k := pow_pos B_pos _
  have he (i : ℕ) (hi : i ∈ range (n + 1)) : B^k = B^(k - i) * B^i := by
    rw [← pow_add, Nat.sub_add_cancel ((mem_range_succ_iff.mp hi).trans hn)]
  dsimp only
  constructor
  · rw [Nat.le_div_iff_mul_le hp, vec, sum_mul, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [he i hi]
    refine le_trans ?_ (Nat.mul_le_mul_left (B^i * f i) (Nat.div_mul_le_self y (B^(k - i))))
    exact le_of_eq (by ring)
  · apply le_of_mul_le_mul_right _ hp
    refine (Nat.div_mul_le_self _ _).trans ?_
    rw [vec, ← sum_add_distrib, sum_mul, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [he i hi]
    refine (Nat.mul_le_mul_left (B^i * f i)
      (Nat.lt_mul_div_succ y (pow_pos B_pos (k - i))).le).trans_eq ?_
    ring

private theorem digit_dot (f : ℕ → ℕ) (y : ℕ) (hn : n ≤ k)
    (hw : ∀ i ≤ n, slot y (k - i) < 2 ^ 44)
    (hs : (∑ i ∈ range (n + 1), f i) * 2 ^ 44 < B) :
    (∑ i ∈ range (n + 1), f i * slot y (k - i)) ≤ slot (vec B (n + 1) f * y) k := by
  let S := ∑ i ∈ range (n + 1), f i * slot y (k - i)
  let K := ∑ i ∈ range (n + 1), f i * (y / B^(k - i) / B)
  have hc : S + B*K = ∑ i ∈ range (n + 1), f i * (y / B^(k - i)) := by
    unfold S K
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm B, ← mul_add, slot_eq]
    exact congrArg (f i * ·) (Nat.mod_add_div _ _)
  have hz : S + (∑ i ∈ range (n + 1), f i) < B := by
    refine lt_of_le_of_lt ?_ hs
    unfold S
    rw [← sum_add_distrib, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (hw i (mem_range_succ_iff.mp hi))
  obtain ⟨hl, hu⟩ := align f y hn
  change S ≤ slot (vec B (n + 1) f * y) k
  rw [slot_eq, atDigit]
  rw [← hc] at hl hu
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hl
  rw [he, add_right_comm S, Nat.add_mul_mod_self_left]
  rw [he] at hu
  rw [Nat.mod_eq_of_lt (show S + e < B by omega)]
  exact Nat.le_add_right _ _

theorem sum_cost (ha : a ≤ 73) (h : Good a (n + 1) x) (hn : n ≤ 315) (hd : 41 ≤ d)
    (hw : ∀ i ≤ n, rate d i < 2 ^ 44) :
    (∑ i ∈ range (n + 1), slot x i * rate d i) ≤ cost d x := by
  have hh : (∑ i ∈ range (n + 1), slot x i) ≤ 316 * 2^73 := by
    refine (sum_le_sum (s := range (n + 1)) (g := fun _ => 2^73)
      (fun i hi => (h.small _ (mem_range.mp hi)).le.trans
        (Nat.pow_le_pow_right (by decide) ha))).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hs := (Nat.mul_le_mul_right (2 ^ 44) hh).trans_lt (by decide : 316 * 2^73 * 2 ^ 44 < B)
  have hc := digit_dot (slot x) (rates d) (by unfold index; omega : n ≤ index d) hw hs
  rw [h.rep] at hc
  exact hc

private theorem rem_digit (x : ℕ) (hj : j < n) :
    atDigit B (x % B^n) j = atDigit B x j := by
  rw [atDigit, atDigit, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
    ← pow_succ, Nat.mod_mod_of_dvd x (pow_dvd_pow B hj)]

theorem limits_vec (d n : ℕ) : limits d n = vec B (n + 1) (inv d) := by
  have hl : limits d n < B^(n + 1) := Nat.mod_lt _ (pow_pos B_pos _)
  rw [← recover B_pos hl]
  refine vec_congr fun i hi => ?_
  rw [limits, rem_digit _ hi, Nat.shiftRight_eq_div_pow, pow_mul, inv, slot_eq]
  change atDigit B (back d / B^(250-d)) i = atDigit B (back d) (250-d+i)
  rw [atDigit, atDigit, Nat.div_div_eq_div_mul, pow_add]

theorem peak_ok (h : Good 68 (n + 1) x) (hy : y < 2 ^ 56)
    (hb : ∀ i ≤ n, inv d i < 2 ^ 54 ∧ inv d i * rate d i ≤ 2 ^ 64)
    (hc : maximum 128 (n + 1) (2 ^ 16 * x) (y * limits d n) = y * limits d n)
    (hj : j ≤ n) : slot x j * rate d j ≤ y * 2^48 := by
  have hf : Radix (2^127) (n + 1) (fun i => 2 ^ 16 * slot x i) :=
    fun i hi => (Nat.mul_le_mul_left (2^16) (h.small i hi).le).trans_lt (by decide)
  have hg : Radix (2^127) (n + 1) (fun i => y * inv d i) :=
    fun i hi => (Nat.mul_le_mul hy.le (hb i (by omega)).1.le).trans_lt (by decide)
  have hx : 2 ^ 16 * x = vec B (n + 1) (fun i => 2 ^ 16 * slot x i) := by
    rw [← scale, h.rep]
  rw [hx, limits_vec, scale] at hc
  have he : 2^16 * slot x j ≤ y * inv d j := checked_le hf hg hc (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2 ^ 16)
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ he).trans ?_
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ (hb _ hj).2).trans_eq ?_
  ring

end CollatzLocal.Narrow.Delayed.Window.Audit
end

/-!
# Two price lists for the middle range

The prefix depth determines which continuation applies. The list read in
reverse gives the weighted sum. The other list turns a single upper bound
on the peak into simultaneous comparisons with all unweighted entries.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window.Audit
open Five

def branch (d : ℕ) := if 76 ≤ d then 2037 else 2139
def lev (x : ℕ) := 909 - min x 899
def numerator (d x : ℕ) := branch d ^ (x - 899) * unmarkedDen (lev x)
def denominator (x : ℕ) := 2000 ^ (x - 899) * unmarkedNum (lev x)

def pricesOK (d x : ℕ) : Bool :=
  let w := slot (rates d) (1180 - x)
  let v := slot (back d) (x - 650)
  decide (numerator d x * 2 ^ 32 ≤ w * denominator x ∧
    w < 2 ^ 44 ∧ v < 2 ^ 54 ∧ v * w ≤ 2 ^ 64)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Check the rational prices at all 531 coordinates in the long list.
private theorem long_ok : Swap.checkRange (pricesOK 76) 650 531 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Only the first 351 coordinates are used for the short list.
private theorem short_ok : Swap.checkRange (pricesOK 75) 650 351 = true := by decide +kernel

structure Zone (d n : ℕ) : Prop where
  count : n ≤ 315
  low : 41 ≤ d
  high : d ≤ 250
  extra : 76 ≤ d ∨ 900 - d + n ≤ 1000

variable {d n x j a : ℕ}

private theorem priced (hx : 650 ≤ x) (hu : x ≤ 1180) (hd : 76 ≤ d ∨ x ≤ 1000) :
    pricesOK d x = true := by
  by_cases h : 76 ≤ d
  · have H := Swap.checkRange_sound long_ok hx (by omega)
    simpa only [pricesOK, numerator, branch, rates, back, ite_eq_left h,
      ite_eq_left (by decide : 76 ≤ 76)] using H
  have H := Swap.checkRange_sound short_ok hx (by omega)
  simpa only [pricesOK, numerator, branch, rates, back, ite_eq_right h,
    ite_eq_right (by decide : ¬ 76 ≤ 75)] using H

private theorem ratio (hx : 650 ≤ x) (d : ℕ) :
    (if 76 ≤ d then price x else shortPrice x) = (numerator d x : ℝ) / denominator x := by
  have hlev : lev x ≤ 435 := by unfold lev; omega
  have he : (if 76 ≤ d then price x else shortPrice x) =
      ((branch d : ℝ) / 2000)^(x - 899) / unmarkedWeight (lev x) := by
    by_cases h : x ≤ 899
    · rw [Nat.sub_eq_zero_of_le h, pow_zero, lev, min_eq_left h, shortPrice, ite_eq_left h,
        ite_self, price, ite_eq_left h, min_eq_right (by omega : 909 - x ≤ 435)]
    rw [lev, min_eq_right (by omega : 899 ≤ x), show 909 - 899 = 10 by decide,
      shortPrice, ite_eq_right h, price, ite_eq_right h, branch]
    split <;> simp
  rw [he, unmarkedWeight_early hlev, numerator, denominator, div_pow]
  push_cast
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div]

theorem Zone.info (h : Zone d n) (hj : j ≤ n) :
    (if 76 ≤ d then price (900 - d + j) else shortPrice (900 - d + j)) ≤
      (rate d j : ℝ) / 2 ^ 32 ∧
    rate d j < 2 ^ 44 ∧ inv d j < 2 ^ 54 ∧ inv d j * rate d j ≤ 2 ^ 64 := by
  have hl := h.low
  have hu := h.high
  have hn := h.count
  have hb := h.extra
  have hx : 650 ≤ 900 - d + j := by omega
  have hv := priced hx (by omega) (by omega : 76 ≤ d ∨ 900 - d + j ≤ 1000)
  simp only [pricesOK, decide_eq_true_eq] at hv
  rw [show 1180 - (900 - d + j) = index d - j by unfold index; omega,
    show 900 - d + j - 650 = 250 - d + j by omega] at hv
  refine ⟨?_, hv.2⟩
  have hp : 0 < denominator (900 - d + j) :=
    Nat.mul_pos (by positivity) (unmarkedNum_pos _)
  rw [ratio hx, rate, div_le_div_iff₀ (Nat.cast_pos.mpr hp) (by positivity)]
  exact_mod_cast hv.1

noncomputable def tag (d j : ℕ) : ℝ := delayWeight d * ((rate d j : ℝ) / 2 ^ 32)

theorem tag_nonneg (d j : ℕ) : 0 ≤ tag d j :=
  mul_nonneg (delayWeight_pos _).le (by positivity)

theorem Zone.tag_le (h : Zone d n) (j : ℕ) (hj : j ≤ n) : weight d j ≤ tag d j :=
  mul_le_mul_of_nonneg_left (h.info hj).1 (delayWeight_pos _).le

theorem Zone.dot (h : Zone d n) (ha : a ≤ 73) (hx : Good a (n + 1) x) :
    (∑ i ∈ Finset.range (n + 1), slot x i * rate d i) ≤ cost d x :=
  sum_cost ha hx h.count h.low (fun _ hi => (h.info hi).2.1)

end CollatzLocal.Narrow.Delayed.Window.Audit
end

/-!
# Averaging and the binomial suffix

Convolution with one fair bit averages adjacent fields. The same recurrence
started from a unit mass gives the count probabilities of the suffix.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window.Audit
open Five Diagonal Finset

variable {j n x r a m t : ℕ}

private def tap (f : ℕ → ℝ) (j k : ℕ) : ℝ := if k ≤ j then f (j-k) else 0

private theorem taps (f : ℕ → ℝ) (r j : ℕ) :
    avg f r j = ∑ k ∈ range (r + 1), tap f j k * Swap.p r k := by
  simp only [avg, tap, ite_mul, zero_mul]

theorem avg_step (f : ℕ → ℝ) (r j : ℕ) :
    avg f (r + 1) j = (avg f r j + if j = 0 then 0 else avg f r (j-1)) / 2 := by
  have hp (k : ℕ) : Swap.p (r + 1) (k + 1) = (Swap.p r k + Swap.p r (k + 1)) / 2 := by
    simp only [Swap.p, Nat.choose_succ_succ', Nat.cast_add, pow_succ, add_div, div_div]
  have hz : Swap.p (r + 1) 0 = Swap.p r 0 / 2 := by
    rw [Swap.p, Swap.p, Nat.choose_zero_right, Nat.choose_zero_right, pow_succ, div_div]
  have hu : (∑ i ∈ range (r + 1), tap f j (i + 1) * Swap.p r (i + 1)) +
      tap f j 0 * Swap.p r 0 = avg f r j := by
    rw [taps, ← sum_range_succ' (fun k => tap f j k * Swap.p r k) (r + 1),
      sum_range_succ _ (r + 1), show Swap.p r (r + 1) = 0 by
        simp [Swap.p], mul_zero, add_zero]
  have hl : (∑ i ∈ range (r + 1), tap f j (i + 1) * Swap.p r i) =
      if j = 0 then 0 else avg f r (j-1) := by
    cases j with
    | zero => simp [tap]
    | succ j => simp [taps, tap]
  rw [taps, sum_range_succ' _ (r + 1), hz, ← hu, ← hl]
  simp only [hp, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  ring

theorem avg_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (r j : ℕ) : 0 ≤ avg f r j := by
  unfold avg
  refine sum_nonneg fun k _ => ?_
  split
  · exact mul_nonneg (hf _) (by unfold Swap.p; positivity)
  exact le_rfl

private theorem mean_all (ha : a ≤ 68) (hx : Good a n x) (j : ℕ) :
    plus x j ≤ slot (mean n x) j * 2 := by
  rcases lt_or_ge j (n + 1) with hj | hj
  · exact mean_slot ha hx hj
  rw [plus, hx.outside (by omega : n ≤ j), left, hx.outside (by omega : n ≤ j-1)]
  simp

noncomputable def scaled (b x i : ℕ) : ℝ := (slot x i : ℝ) / 2 ^ b

theorem blur_bound (b : ℕ) (ha : a ≤ 68) (hx : Good a n x) (r j : ℕ) :
    avg (scaled b x) r j ≤ scaled b (blur n x r) j := by
  induction r generalizing j with
  | zero => simp [avg, Swap.p, blur]
  | succ r ih =>
    rw [avg_step, blur]
    have he := (Nat.cast_le (α := ℝ)).mpr (mean_all ha (blur_good ha hx r) j)
    rw [plus, left, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at he
    have hz := div_le_div_of_nonneg_right he (by positivity : 0 ≤ (2 : ℝ)^b)
    have h₀ := ih j
    have h₁ := ih (j-1)
    unfold scaled at h₀ h₁ ⊢
    split
    next hj =>
      rw [ite_eq_left hj, Nat.cast_zero, add_zero, mul_div_right_comm] at hz
      linarith only [hz, h₀]
    next hj =>
      rw [ite_eq_right hj, add_div, mul_div_right_comm] at hz
      linarith only [hz, h₀, h₁]

theorem mode_bound (hx : Good 68 (t + 17) x) (r j : ℕ) :
    avg (scaleAt x) r j ≤ (slot (blur (t + 17) x r) j : ℝ) / 2 ^ 64 :=
  blur_bound 64 le_rfl hx r j

private theorem unit_good : Good 49 1 (2^48) :=
  fits_good (by decide) (by decide +kernel)

theorem bin_good (m : ℕ) : Good 49 (m + 1) (bin m) := by
  rw [bin, Nat.add_comm m 1]
  exact blur_good (by decide) unit_good m

theorem bin_bound (hj : j ≤ m) : Swap.p m j ≤ (slot (bin m) j : ℝ) / 2 ^ 48 := by
  refine le_trans ?_ (blur_bound 48 (by decide) unit_good m j)
  have he : scaled 48 (2^48) 0 = 1 := by
    rw [scaled, show slot (2^48) 0 = 2^48 by decide +kernel]
    norm_num
  unfold avg
  refine le_trans ?_ (single_le_sum (f := fun a =>
    if a ≤ j then scaled 48 (2^48) (j-a) * Swap.p m a else 0) ?_ (mem_range_succ_iff.mpr hj))
  · rw [ite_eq_left (le_refl j), Nat.sub_self, he, one_mul]
  intro i _
  split
  · unfold scaled Swap.p
    positivity
  exact le_rfl

end CollatzLocal.Narrow.Delayed.Window.Audit
end

/-!
# Convolution of nonnegative count bounds

A simultaneous shift combines count k of a prefix with count a of
a suffix at position k+a. The same operation with a constant row of
ones produces the cumulative masses needed for phase displacement.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window.Audit
open Diagonal Finset FourRoute.Harper

variable {j k t m n x : ℕ} {g : ℕ → ℕ → ℕ}

def diag (t m : ℕ) (g : ℕ → ℕ → ℕ) (j : ℕ) :=
  ∑ k ∈ range (t + 1), ∑ a ∈ range (m + 1), if k + a = j then g k a else 0

theorem diag_sum (t m : ℕ) (g : ℕ → ℕ → ℕ) (u : ℕ → ℕ) :
    (∑ j ∈ range (t + m + 1), diag t m g j * u j) =
    ∑ k ∈ range (t + 1), ∑ a ∈ range (m + 1), g k a * u (k + a) := by
  simp only [diag, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have hj : k + a ∈ range (t + m + 1) :=
    mem_range_succ_iff.mpr (Nat.add_le_add (mem_range_succ_iff.mp hk) (mem_range_succ_iff.mp ha))
  simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left hj]

theorem join_vec (v : ℕ → ℕ) (hv : ∀ k ≤ t, v k = vec B (m + 1) (g k)) :
    (∑ k ∈ range (t + 1), v k <<< (128 * k)) = vec B (t + m + 1) (diag t m g) := by
  have he : vec B (t + m + 1) (diag t m g) =
      ∑ j ∈ range (t + m + 1), diag t m g j * B^j :=
    sum_congr rfl fun _ _ => Nat.mul_comm _ _
  rw [he, diag_sum t m g (fun j => B^j)]
  refine sum_congr rfl fun k hk => ?_
  rw [Nat.shiftLeft_eq, pow_mul, hv _ (mem_range_succ_iff.mp hk), vec, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  change B^a * g k a * B^k = _
  rw [pow_add]
  ring

private theorem unique (v : ℕ → ℕ) (m j k : ℕ) :
    (∑ a ∈ range (m + 1), if k + a = j then v a else 0) =
      if k ≤ j ∧ j - k ≤ m then v (j-k) else 0 := by
  split
  next h =>
    rw [sum_eq_single (j-k)]
    · exact ite_eq_left (by omega)
    · exact fun i _ hi => ite_eq_right (by omega)
    intro ha
    exact (ha (mem_range_succ_iff.mpr h.2)).elim
  next h =>
    refine sum_eq_zero fun i hi => ite_eq_right ?_
    rw [mem_range] at hi
    omega

theorem diag_cap {C : ℕ} (hg : ∀ k ≤ t, ∀ a ≤ m, g k a ≤ C) (j : ℕ) :
    diag t m g j ≤ (t + 1) * C := by
  unfold diag
  refine (sum_le_sum (g := fun _ => C) ?_).trans_eq ?_
  · intro k hk
    rw [unique (g k)]
    split
    next h => exact hg _ (mem_range_succ_iff.mp hk) _ h.2
    exact Nat.zero_le _
  rw [sum_const, card_range, smul_eq_mul]

private theorem bin_copies (m : ℕ) :
    bin m * copies B (m + 1) =
      vec B (m + m + 1) (diag m m (fun k _ => slot (bin m) k)) := by
  have hv (k : ℕ) (_ : k ≤ m) :
      slot (bin m) k * copies B (m + 1) = vec B (m + 1) (fun _ => slot (bin m) k) :=
    copies_eq (by decide) _ _
  rw [← join_vec (g := fun k _ => slot (bin m) k) (fun k => slot (bin m) k * copies B (m + 1)) hv]
  conv => lhs; lhs; rw [← (bin_good m).rep]
  rw [vec, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.shiftLeft_eq, pow_mul]
  change _ = _ * B^k
  ring

private theorem sum_bin_lt (hm : m ≤ 315) (hj : j ≤ m) :
    (∑ k ∈ range j, slot (bin m) k) < 2^58 := by
  refine lt_of_le_of_lt (sum_le_sum (g := fun _ => (2:ℕ)^49)
    (fun i hi => ((bin_good m).small i (by rw [mem_range] at hi; omega)).le)) ?_
  rw [sum_const, card_range, smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (hj.trans hm)).trans_lt (by decide)

theorem cum_slot (hm : m ≤ 315) (hj : j ≤ m) :
    slot (cum m) j = ∑ k ∈ range j, slot (bin m) k := by
  have hs : Radix B (m + m + 1) (diag m m (fun k _ => slot (bin m) k)) := by
    intro i _
    have hc : ∀ k ≤ m, ∀ _a ≤ m, slot (bin m) k ≤ 2^49 :=
      fun k hk _ _ => ((bin_good m).small k (by omega)).le
    refine (diag_cap (g := fun k _ => slot (bin m) k) hc i).trans_lt ?_
    exact (Nat.mul_le_mul_right _ (by omega : m + 1 ≤ 316)).trans_lt (by decide)
  rw [slot_eq, cum, rem_digit _ (by omega : j < m + 1), Nat.shiftLeft_eq, atDigit]
  change bin m * copies B (m + 1) * B / B^j % B = _
  cases j with
  | zero => simp
  | succ j =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_left _ B_pos, bin_copies]
    change atDigit B (vec B _ _) j = _
    rw [hs.get (by omega : j < m + m + 1), diag]
    have hun (k : ℕ) := unique (fun _ => slot (bin m) k) m j k
    simp_rw [hun]
    have he (k : ℕ) : (k ≤ j ∧ j - k ≤ m) ↔ k < j + 1 := by omega
    simp only [he]
    rw [← sum_filter, show (range (m + 1)).filter (fun k => k < j + 1) = range (j + 1) by
      ext k; simp; omega]

theorem cum_good (hm : m ≤ 315) : Good 58 (m + 1) (cum m) where
  rep := by
    have hx : cum m < B^(m + 1) := Nat.mod_lt _ (pow_pos B_pos _)
    simp only [funext (slot_eq (cum m)), recover B_pos hx]
  small := by
    intro j hj
    rw [cum_slot hm (by omega : j ≤ m)]
    exact sum_bin_lt hm (by omega)

theorem cum_bound (hm : m ≤ 315) (hj : j ≤ m) :
    (ball m j : ℝ) / 2^m ≤ (slot (cum m) j : ℝ) / 2^48 := by
  rw [cum_slot hm hj, ball, Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
  exact sum_le_sum fun i hi => bin_bound (by rw [mem_range] at hi; omega : i ≤ m)

end CollatzLocal.Narrow.Delayed.Window.Audit
end

/-!
# Drift and endpoint error

For each prefix count, cap the phase estimate at twice the suffix mass.
After shifting the resulting rows, divide by 2^40 with upward rounding.
This leaves 56 fractional bits for the aggregate and enough space for
the final multiplication by the price list.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window.Audit
open Five Finset Diagonal FourRoute.Harper

variable {e : Envelope} {h l d t m k a : ℕ}

private theorem slope_le (h l t k : ℕ) :
    angleCap h l * 3 ^ k / 2 ^ t ≤ (slope h l t k : ℝ) / 2 ^ 40 := by
  let v := 2 ^ 40 * 44 * h * 3 ^ k
  have hv : v ≤ (v + 6) / 7 * 7 := by omega
  have he : v ≤ slope h l t k * 2 ^ (l + t) * 7 :=
    hv.trans (Nat.mul_le_mul_right _ (le_raise (l + t) ((v + 6) / 7)))
  have he' : (2 : ℝ)^40 * 44 * h * 3^k ≤ (slope h l t k : ℝ) * 2^(l + t) * 7 := by
    exact_mod_cast he
  rw [angleCap, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [pow_add] at he'
  convert! he' using 1 <;> ring

def atom (h l t m k a : ℕ) :=
  if 2^50 ≤ slope h l t k then 2 * slot (bin m) a
  else min (2 * slot (bin m) a) (raise 40 (slope h l t k * slot (cum m) a))

private theorem atom_le (ha : a ≤ m) : atom h l t m k a ≤ 2^50 := by
  have hp : 2 * slot (bin m) a ≤ 2^50 :=
    Nat.mul_le_mul_left 2 ((bin_good m).small a (by omega)).le
  rw [atom]
  split
  · exact hp
  exact (min_le_left _ _).trans hp

private theorem part_vec (h l t k : ℕ) (hm : m ≤ 315) :
    part h l t m k = vec B (m + 1) (atom h l t m k) := by
  have hb : 2 * bin m = vec B (m + 1) (fun a => 2 * slot (bin m) a) := by
    rw [← scale, (bin_good m).rep]
  unfold part
  dsimp only
  by_cases hz : 2^50 ≤ slope h l t k
  · simpa only [ite_eq_left hz, show atom h l t m k = (fun a => 2 * slot (bin m) a) by
      funext a; rw [atom, ite_eq_left hz]] using hb
  have hs : slope h l t k * cum m =
      vec B (m + 1) (fun a => slope h l t k * slot (cum m) a) := by
    rw [← scale, (cum_good hm).rep]
  have h₁ : Radix (2^127) (m + 1) (fun a => 2 * slot (bin m) a) :=
    fun i hi => (Nat.mul_le_mul_left 2 ((bin_good m).small i hi).le).trans_lt (by decide)
  have h₂ : Radix (2^127) (m + 1) (fun a => slope h l t k * slot (cum m) a) :=
    fun i hi => (Nat.mul_le_mul (lt_of_not_ge hz).le
      ((cum_good hm).small i hi).le).trans_lt (by decide)
  have h₃ : Radix (2^127) (m + 1)
      (fun a => raise 40 (slope h l t k * slot (cum m) a)) := by
    intro i hi
    have hq := h₂ i hi
    change slope h l t k * slot (cum m) i < 2^127 at hq
    change (slope h l t k * slot (cum m) i + (2^40 - 1)) / 2^40 < 2^127
    omega
  rw [ite_eq_right hz, hb, hs, up_vec (by decide : 40 ≤ 126) h₂, smaller_vec h₁ h₃]
  exact vec_congr fun a _ => by rw [atom, ite_eq_right hz]

private theorem drift_le (hm : m ≤ 315) (ha : a ≤ m) (h l t k : ℕ) :
    drift (angleCap h l) t m k a ≤ (atom h l t m k a : ℝ) / 2^48 := by
  have hp : drift (angleCap h l) t m k a ≤ ((2 * slot (bin m) a : ℕ) : ℝ) / 2^48 := by
    refine (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left (bin_bound ha)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  rw [atom]
  split
  · exact hp
  rcases le_total (2 * slot (bin m) a) (raise 40 (slope h l t k * slot (cum m) a)) with hv | hv
  · rwa [min_eq_left hv]
  rw [min_eq_right hv]
  unfold drift
  refine (min_le_right _ _).trans ?_
  rw [mul_div_assoc]
  refine (mul_le_mul (slope_le h l t k) (cum_bound hm ha) (by positivity) (by positivity)).trans ?_
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by positivity)]
  exact_mod_cast le_raise 40 (slope h l t k * slot (cum m) a)

def fee (e : Envelope) (h l t m k a : ℕ) :=
  slot e.raw k * atom h l t m k a + slot e.err k * slot (bin m) a

theorem fee_bound (e : Envelope) (h l t k : ℕ) (hm : m ≤ 315) (ha : a ≤ m) :
    normAt e.raw k * drift (angleCap h l) t m k a + normAt e.err k * Swap.p m a ≤
      (fee e h l t m k a : ℝ) / 2^96 := by
  refine (add_le_add (mul_le_mul_of_nonneg_left (drift_le hm ha h l t k)
    (by unfold normAt; positivity)) (mul_le_mul_of_nonneg_left (bin_bound ha)
    (by unfold normAt; positivity))).trans_eq ?_
  rw [fee, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, add_div, normAt, normAt]
  simp only [show ∀ x j, digit x j = slot x j from fun _ _ => rfl]
  ring

private theorem block_vec (e : Envelope) (h l t k : ℕ) (hm : m ≤ 315) :
    block e h l t m k = vec B (m + 1) (fee e h l t m k) := by
  rw [block, part_vec h l t k hm, scale]
  have he : slot e.err k * bin m = vec B (m + 1) (fun a => slot e.err k * slot (bin m) a) := by
    rw [← scale, (bin_good m).rep]
  rw [he, add_vec]
  rfl

private theorem fee_small (hr : Good 52 (t + 1) e.raw) (he : Good 52 (t + 1) e.err)
    (hk : k ≤ t) (ha : a ≤ m) : fee e h l t m k a ≤ 2^103 := by
  have h₁ := Nat.mul_le_mul (hr.small k (by omega)).le
    (atom_le (h := h) (l := l) (t := t) (k := k) ha)
  have h₂ := Nat.mul_le_mul (he.small k (by omega)).le ((bin_good m).small a (by omega)).le
  exact (Nat.add_le_add h₁ h₂).trans (by decide)

private theorem aggregate (hr : Good 52 (t + 1) e.raw) (he : Good 52 (t + 1) e.err)
    (hn : t + m ≤ 315) (h l : ℕ) :
    Good 73 (t + m + 1) (losses e h l t m) ∧
    ∀ j ≤ t + m, diag t m (fee e h l t m) j ≤ slot (losses e h l t m) j * 2^40 := by
  let f := diag t m (fee e h l t m)
  have hf (j : ℕ) : f j ≤ 316 * 2^103 :=
    (diag_cap (g := fee e h l t m) (fun _ hk _ ha => fee_small hr he hk ha) j).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hv : Radix (2^127) (t + m + 1) f := fun j _ => (hf j).trans_lt (by decide)
  have hu : Radix (2^73) (t + m + 1) (fun j => raise 40 (f j)) := by
    intro j _
    have hj := hf j
    change (f j + (2^40 - 1)) / 2^40 < 2^73
    omega
  have hsum : losses e h l t m = vec B (t + m + 1) (fun j => raise 40 (f j)) := by
    rw [losses, Orbit.acc_eq, join_vec (block e h l t m)
      (g := fee e h l t m) (fun k _ => block_vec e h l t k (by omega))]
    exact up_vec (by decide) hv
  rw [hsum]
  refine ⟨good_vec (by decide) hu, fun j hj => ?_⟩
  rw [slot_vec (expand (by decide) hu) (by omega : j < t + m + 1)]
  exact le_raise 40 _

private theorem loss_nat (hr : Good 52 (t + 1) e.raw) (he : Good 52 (t + 1) e.err)
    (hz : Zone d (t + m)) (h l : ℕ) :
    (∑ k ∈ range (t + 1), ∑ a ∈ range (m + 1), fee e h l t m k a * rate d (k + a)) ≤
      cost d (losses e h l t m) * 2^40 := by
  obtain ⟨hg, hu⟩ := aggregate hr he hz.count h l
  rw [← diag_sum t m (fee e h l t m) (rate d)]
  refine le_trans ?_ (Nat.mul_le_mul_right (2^40) (hz.dot le_rfl hg))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [Nat.mul_right_comm _ (rate d j) (2^40)]
  exact Nat.mul_le_mul_right _ (hu j (mem_range_succ_iff.mp hj))

theorem loss_bound (hr : Good 52 (t + 1) e.raw) (he : Good 52 (t + 1) e.err)
    (hz : Zone d (t + m)) (h l : ℕ) :
    (∑ k ∈ range (t + 1), normAt e.raw k *
      ∑ a ∈ range (m + 1), drift (angleCap h l) t m k a * tag d (k + a)) +
    (∑ k ∈ range (t + 1), normAt e.err k *
      ∑ a ∈ range (m + 1), Swap.p m a * tag d (k + a)) ≤
      delayWeight d * cost d (losses e h l t m) / 2^88 := by
  have hn := hz.count
  have hn' : (∑ k ∈ range (t + 1), ∑ a ∈ range (m + 1),
      (fee e h l t m k a : ℝ) * rate d (k + a)) ≤ (cost d (losses e h l t m) : ℝ) * 2^40 := by
    exact_mod_cast loss_nat hr he hz h l
  refine le_trans ?_ ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn' (delayWeight_pos d).le)
      (by positivity : 0 ≤ (2:ℝ)^128)).trans_eq (by ring))
  rw [← sum_add_distrib]
  conv => rhs; rw [mul_sum, sum_div]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  conv => rhs; rw [mul_sum, sum_div]
  refine sum_le_sum fun a ha => ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  refine (mul_le_mul_of_nonneg_right
    (fee_bound e h l t k (by omega : m ≤ 315) (mem_range_succ_iff.mp ha))
    (tag_nonneg _ _)).trans_eq ?_
  unfold tag
  ring

end CollatzLocal.Narrow.Delayed.Window.Audit
end

/-!
# Audited upper bound for a delayed angular envelope

The load of a mode is controlled by its weighted sum and peak. Since
the entries are nonnegative, the sum of squares is at most their sum
times the peak. The two additional estimates for the lowest modes are
used only within the certified count range.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window.Audit
open Five Orbit Finset

noncomputable section

def charge (d v : ℕ) := delayWeight d * v / 2^48
def mass (d s : ℕ) := delayWeight d * s / 2^96

variable {i d t n r p s v z a b q h l R cert : ℕ} {e : Envelope}

private theorem energy_le (d : ℕ) (h : eNum i * s * p ≤ 1000 * v ^ 2 * 2 ^ 48) :
    √(energy i * (mass d s * charge d p)) ≤ charge d v := by
  have hd := delayWeight_pos d
  have hr : (eNum i : ℝ) * s * p ≤ 1000 * (v : ℝ)^2 * 2^48 := by exact_mod_cast h
  rw [charge, mass, charge, energy_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hu := mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ delayWeight d ^ 2 / (1000 * 2^144))
  convert! hu using 1 <;> ring

private theorem cap_le (d : ℕ) (h : a * s + b * p * 2 ^ 48 ≤ 1000 * v * 2 ^ 48) :
    ((a:ℝ)/1000) * mass d s + ((b:ℝ)/1000) * charge d p ≤ charge d v := by
  have hd := delayWeight_pos d
  have hr : (a:ℝ) * s + b * (p:ℝ) * 2^48 ≤ 1000 * (v:ℝ) * 2^48 := by exact_mod_cast h
  have hu := mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ delayWeight d / (1000 * 2^96))
  unfold mass charge
  convert! hu using 1 <;> ring

private theorem flex_le (d : ℕ) (h : upper n i s v p) :
    flex n i (mass d s) (mass d s * charge d p) (charge d p) ≤ charge d v := by
  rcases h with h | ⟨hn, hi, h | h⟩
  · have he := energy_le d h
    rw [flex]
    split
    · rw [swing]
      split
      · exact (min_le_left _ _).trans he
      exact he
    exact he
  · rw [flex, ite_eq_left hn, swing, ite_eq_left hi]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (cap_le d h))
  rw [flex, ite_eq_left hn, swing, ite_eq_left hi]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (cap_le d h))

def rawSum (e : Envelope) (t r d i : ℕ) :=
  cost d (blur (t + 17) (e.mode i) r)

def S (e : Envelope) (t r d i : ℕ) := mass d (rawSum e t r d i)
def T (d z i : ℕ) := charge d (peak z i)
def Q (e : Envelope) (t r d z i : ℕ) := S e t r d i * T d z i

private theorem lane_sound (hz : Zone d (t + (16 + r)))
    (hfit : Good 68 (t + 17) (e.mode i)) (h : lane e t r d z i = true) :
    let n := t + (16 + r)
    let Y := fun j => avg (scaleAt (e.mode i)) r j * tag d j
    (∑ j ∈ range (n + 1), Y j) ≤ S e t r d i ∧
    (∑ j ∈ range (n + 1), Y j ^ 2) ≤ Q e t r d z i ∧
    (∀ j ≤ n, Y j ≤ T d z i) ∧
    flex n i (S e t r d i) (Q e t r d z i) (T d z i) ≤ charge d (score z i) := by
  intro n Y
  let f := blur (t + 17) (e.mode i) r
  have hf : Good 68 (n + 1) f := by
    rw [show n + 1 = t + 17 + r by unfold n; omega]
    exact blur_good le_rfl hfit r
  simp only [lane, decide_eq_true_eq] at h
  have hd := delayWeight_pos d
  have hpoint (j : ℕ) :
      Y j ≤ delayWeight d * ((slot f j : ℝ) * rate d j) / 2^96 := by
    refine (mul_le_mul_of_nonneg_right (mode_bound hfit r j) (tag_nonneg d j)).trans_eq ?_
    unfold tag f
    ring
  have hs : (∑ j ∈ range (n + 1), Y j) ≤ S e t r d i := by
    have hu : (∑ j ∈ range (n + 1), (slot f j : ℝ) * rate d j) ≤ (cost d f : ℝ) := by
      exact_mod_cast hz.dot (by decide : 68 ≤ 73) hf
    refine (sum_le_sum fun j _ => hpoint j).trans ?_
    rw [← sum_div, ← mul_sum]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hd.le) (by positivity)
  have ht (j : ℕ) (hj : j ≤ n) : Y j ≤ T d z i := by
    have hp : peak z i < 2 ^ 56 := Nat.mod_lt _ (by positivity)
    have hk := peak_ok hf hp (fun _ hi => (hz.info hi).2.2) h.1 hj
    have hu : (slot f j : ℝ) * rate d j ≤ peak z i * (2 : ℝ)^48 := by exact_mod_cast hk
    refine (hpoint j).trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hd.le)
      (by positivity : 0 ≤ (2:ℝ)^96)).trans_eq ?_)
    unfold T charge
    ring
  refine ⟨hs, ?_, ht, flex_le d h.2⟩
  have hp : 0 ≤ T d z i := by unfold T charge; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hp)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (ht j (mem_range_succ_iff.mp hj))
    (mul_nonneg (avg_nonneg (fun _ => by unfold scaleAt; positivity) _ _) (tag_nonneg _ _))

private theorem terminal (hd : d ≤ 250)
    (hfinal : 1000 * unmarkedNum (d + 9) * total e h l t r d z ≤
      999 * unmarkedDen (d + 9) * 2 ^ 88) :
    (∑ i ∈ range 16, charge d (score z i)) +
      delayWeight d * cost d (losses e h l t (16 + r)) / 2^88 ≤ 0.999 := by
  have he : (∑ i ∈ range 16, charge d (score z i)) +
      delayWeight d * cost d (losses e h l t (16 + r)) / 2^88 =
      delayWeight d * total e h l t r d z / 2^88 := by
    unfold charge total
    rw [← sum_div, ← mul_sum, acc_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
      Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hden := (Nat.cast_pos (α := ℝ)).mpr (unmarkedDen_pos (d + 9))
  have hc := (Nat.cast_le (α := ℝ)).mpr hfinal
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
  rw [he, delayWeight, unmarkedWeight_early (by omega : d + 9 ≤ 435),
    div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
  linear_combination hc / 1000

/-- Every extension up to the recorded endpoint satisfies the real cost test. -/
theorem checked (hok : passes e q h l t R cert = true) (r : ℕ) (hr : r ≤ R) :
    Invoice e q h l t r := by
  simp only [passes, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨ha, he⟩, hm⟩, ht⟩ := hok
  have hv := Swap.checkRange_sound ht (Nat.zero_le r) (by omega)
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hn, hd, hx⟩, hl⟩, hc⟩ := hv
  let d := depth q (t + r)
  let z := quote cert r
  have hz : Zone d (t + (16 + r)) :=
    ⟨hn, le_max_left _ _, hd, hx⟩
  have lanes (i : ℕ) (hi : i < 16) := lane_sound hz
    (fits_good (by decide : 68 ≤ 128)
      (Swap.checkRange_sound (f := fun k => fits 68 (t + 17) (e.mode k)) hm
        (Nat.zero_le i) (by omega)))
    (Swap.checkRange_sound hl (Nat.zero_le i) (by omega))
  refine ⟨tag d, S e t r d, Q e t r d z, T d z, hz.tag_le,
    fun i hi => (lanes i hi).1, fun i hi => (lanes i hi).2.1,
    fun i hi => (lanes i hi).2.2.1, ?_⟩
  rw [add_assoc]
  exact (add_le_add (sum_le_sum fun i hi => (lanes i (mem_range.mp hi)).2.2.2)
    (loss_bound (fits_good (by decide) ha) (fits_good (by decide) he) hz h l)).trans
      (terminal hd hc)

end
end CollatzLocal.Narrow.Delayed.Window.Audit
end
