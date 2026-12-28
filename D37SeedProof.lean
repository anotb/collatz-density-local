module

public import Level.Five.GateNarrowNativeTail
public import Level.Five.KrawPhaseWord
public import D37Seed
public import Level.Five.GateNarrowNativeTransfer
public import Mathlib.Data.Nat.Log
public import Level.Five.GateNarrowErrorStrip
public import D37VisitBase
public import Level.Five.GateNarrowSelectRestrict
public import CollatzPosDens.Transfer.RefDensityMean

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

/-! Absolute upper tail and finite terminal clock payment. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
noncomputable section

def envelope (x : ℝ) : ℝ := (1+2*x)/(1+x)^2

theorem envelope_large {x : ℝ} (hx : 1/2 ≤ x) :
    envelope (2*x) + envelope ((2*x-1)/3) ≤ 2 * envelope x := by
  have hx0 : 0 ≤ x := by linarith
  have he : 2 * envelope x - envelope (2*x) - envelope ((2*x-1)/3) =
      1 / (4 * (1+x)^2 * (2*x+1)^2) := by
    unfold envelope
    rw [show 1+(2*x-1)/3 = 2*(1+x)/3 by ring, add_comm (2*x) 1]
    field_simp
    ring
  linarith only [he, show (0:ℝ) ≤ 1/(4 * (1+x)^2 * (2*x+1)^2) by positivity]

theorem envelope_small {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    envelope (2*x) + 1 ≤ 2 * envelope x := by
  have hp : 0 ≤ 1-2*x^2 := by nlinarith
  have he : 2 * envelope x - envelope (2*x) - 1 =
      (2*x^2*(1-2*x^2))/((1+x)^2 * (1+2*x)^2) := by
    unfold envelope
    field_simp
    ring
  linarith only [he, show 0 ≤ (2*x^2*(1-2*x^2))/((1+x)^2*(1+2*x)^2) by positivity]

theorem offset_tail (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    nativeAvg n (nativeOver x) ≤ envelope x := by
  induction n generalizing x with
  | zero =>
    simp only [nativeAvg, allWords, sum_singleton, nativeOver, boff, Rat.cast_zero,
      ite_eq_right (not_lt.mpr hx), pow_zero, div_one]
    unfold envelope
    positivity
  | succ n ih =>
    have h0 : (fun w => nativeOver x (false :: w)) = nativeOver (2*x) := by
      funext w
      norm_num [nativeOver, boff]
      split_ifs <;> first | rfl | linarith
    have h1 : (fun w => nativeOver x (true :: w)) = nativeOver ((2*x-1)/3) := by
      funext w
      norm_num [nativeOver, boff]
      split_ifs <;> first | rfl | linarith
    rw [nativeAvg_step, h0, h1, div_le_iff₀ (by norm_num : (0:ℝ)<2), mul_comm (envelope x)]
    have hh := ih (show 0 ≤ 2*x by positivity)
    rcases le_total (1/2:ℝ) x with h|h
    · exact (add_le_add hh (ih (by linarith))).trans (envelope_large h)
    have ht : nativeAvg n (nativeOver ((2*x-1)/3)) ≤ 1 := by
      rw [← nativeAvg_const n 1]
      exact nativeAvg_mono (fun w _ => by unfold nativeOver; split <;> norm_num)
    exact (add_le_add hh ht).trans (envelope_small hx h)

theorem tail8192 (n : ℕ) :
    nativeAvg n (nativeOver 8192) ≤ 1/4096 :=
  (offset_tail n (by norm_num : (0:ℝ) ≤ 8192)).trans (by norm_num [envelope])

variable (pay : ℕ → ℝ)

def event (j : ℕ) (a b : ℝ) (w : BWord) : ℝ :=
  if a < (boff w : ℝ) ∧ (boff w : ℝ) ≤ b then pay (j + ones w) else 0

noncomputable def future (n j : ℕ) (a b : ℝ) : ℝ :=
  nativeAvg n (event pay j a b)

theorem future_step (n j : ℕ) (a b : ℝ) :
    future pay (n+1) j a b =
      (future pay n j (2*a) (2*b) + future pay n (j+1) ((2*a-1)/3) ((2*b-1)/3)) / 2 := by
  have h0 : (fun w => event pay j a b (false :: w)) = event pay j (2*a) (2*b) := by
    funext w
    have he : ones (false :: w) = ones w := by simp [ones]
    have hc : (boff (false :: w) : ℝ) = (boff w : ℝ)/2 := by norm_num [boff]; ring
    have hr : (a < (boff w : ℝ)/2 ∧ (boff w : ℝ)/2 ≤ b) ↔
        2*a < (boff w : ℝ) ∧ (boff w : ℝ) ≤ 2*b := by constructor <;> intro h <;> constructor <;> linarith
    simp only [event, he, hc, hr]
  have h1 : (fun w => event pay j a b (true :: w)) =
      event pay (j+1) ((2*a-1)/3) ((2*b-1)/3) := by
    funext w
    have he : j + ones (true :: w) = j+1 + ones w := by simp [ones]; omega
    have hc : (boff (true :: w) : ℝ) = (1 + 3 * (boff w : ℝ))/2 := by norm_num [boff]; ring
    have hr : (a < (1+3*(boff w : ℝ))/2 ∧ (1+3*(boff w : ℝ))/2 ≤ b) ↔
        (2*a-1)/3 < (boff w : ℝ) ∧ (boff w : ℝ) ≤ (2*b-1)/3 := by
      constructor <;> intro h <;> constructor <;> linarith
    simp only [event, he, hc, hr]
  unfold future
  rw [nativeAvg_step, h0, h1]


variable {n j : ℕ} {a b : ℝ}

def bin (n j : ℕ) : ℝ :=
  (∑ k ∈ range (n+1), (n.choose k : ℝ) * pay (j+k))/2^n

def Pays : Prop := ∀ i, 0 ≤ pay i ∧ pay i ≤ 1

theorem future_nonneg (hp : Pays pay) :
    0 ≤ future pay n j a b := by
  unfold future nativeAvg
  refine div_nonneg (sum_nonneg fun w _ => ?_) (by positivity)
  unfold event
  split
  · exact (hp _).1
  exact le_rfl

theorem future_terminal (hp : Pays pay) (ha : a < 0) (hb : 8192 ≤ b) :
    bin pay n j - 1/4096 ≤ future pay n j a b := by
  have hh : bin pay n j = nativeAvg n (fun w => pay (j+ones w)) := by
    unfold bin nativeAvg
    rw [Kraw.sum_words_count n (fun k => pay (j+k))]
  rw [hh,future]
  refine (sub_le_sub_left (tail8192 n) _).trans ?_
  unfold nativeAvg
  rw [← sub_div, ← sum_sub_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
  have h0 := ha.trans_le (Rat.cast_nonneg.mpr (boff_nonneg w))
  have h1 := hp (j+ones w)
  by_cases h : (boff w : ℝ) ≤ 8192
  · rw [event,ite_eq_left ⟨h0,h.trans hb⟩,nativeOver,ite_eq_right (not_lt.mpr h),sub_zero]
  rw [nativeOver,ite_eq_left (lt_of_not_ge h),event]
  split <;> linarith only [h1.1,h1.2]

#print axioms offset_tail
#print axioms tail8192
#print axioms future_step
#print axioms future_terminal
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed
end

/-! The offset summed over one count slice is bounded by a lower binomial tail. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed
open Finset _root_.CollatzLocal.Five CollatzLocal.Binary CollatzPosDens.Level.FixedTime
noncomputable section

def below (n k : ℕ) : ℝ := ∑ i ∈ range k, (n.choose i : ℝ)

theorem below_step (n k : ℕ) :
    below (n+1) (k+1) = below n (k+1) + below n k := by
  unfold below
  rw [sum_range_succ' _ k, sum_range_succ' (fun i => (n.choose i : ℝ)) k]
  simp only [Nat.choose_succ_succ', Nat.cast_add, sum_add_distrib, Nat.choose_zero_right]
  ring

theorem below_bound {n k : ℕ} (hk : k ≤ n) :
    ((n:ℝ)-2*k+2) * below n k ≤ k * (n.choose k : ℝ) := by
  let g (i : ℕ) : ℝ := i * (n.choose i : ℝ)
  unfold below
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range k, (g (i+1)-g i) := by
      refine sum_le_sum fun i hi => ?_
      have hl := mem_range.mp hi
      have ha : (n.choose (i+1):ℝ)*((i:ℝ)+1) = (n.choose i:ℝ)*((n:ℝ)-i) := by
        rw [← Nat.cast_sub (by omega : i ≤ n)]
        exact_mod_cast Nat.choose_succ_right_eq n i
      have ht : (i:ℝ)+1 ≤ k := by exact_mod_cast hl
      dsimp [g]
      push_cast
      linarith only [ha, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) (n.choose i))]
    _ = _ := by rw [sum_range_sub]; simp [g]

def piece (k : ℕ) (w : BWord) : ℝ := if ones w = k then (boff w : ℝ) else 0

theorem sum_piece (n k : ℕ) : ∑ w ∈ allWords n, piece k w ≤ below n k := by
  induction n generalizing k with
  | zero =>
    simp only [allWords, sum_singleton, piece, boff, Rat.cast_zero, ite_self]
    unfold below
    positivity
  | succ n ih =>
    rw [Kraw.sum_words_cons]
    have h0 (w : BWord) : piece k (false :: w) = piece k w / 2 := by
      simp only [piece, show ones (false :: w) = ones w by simp [ones]]
      split <;> norm_num [boff]
      ring
    simp only [h0, ← sum_div]
    cases k with
    | zero =>
      have h1 (w : BWord) : piece 0 (true :: w) = 0 := by simp [piece, ones]
      have he := ih 0
      simp only [h1, sum_const_zero, below, range_zero, sum_empty] at he ⊢
      linarith only [he]
    | succ k =>
      have h1 (w : BWord) : piece (k+1) (true :: w) =
          ((if ones w = k then (1:ℝ) else 0) + 3 * piece k w) / 2 := by
        simp only [piece, show ones (true :: w) = ones w + 1 by simp [ones],
          Nat.add_right_cancel_iff]
        split <;> norm_num [boff]
        ring
      have h2 : (∑ w ∈ allWords n, if ones w = k then (1:ℝ) else 0) =
          (n.choose k:ℝ) := by rw [← sum_filter, sum_const, bin_card, nsmul_eq_mul, mul_one]
      simp only [h1, ← sum_div, sum_add_distrib, ← mul_sum, h2, below_step]
      have hh : below n (k+1) = below n k + (n.choose k:ℝ) := by
        unfold below
        rw [sum_range_succ]
      linarith only [hh, ih k, ih (k+1)]

theorem offset_bound (w : BWord) : (boff w : ℝ) ≤ (3/2:ℝ)^ones w - 1 := by
  induction w with
  | nil => simp [boff]
  | cons b w ih =>
    cases b
    · have h : (boff (false::w) : ℝ) = (boff w : ℝ)/2 := by norm_num [boff]; ring
      rw [h, show ones (false::w) = ones w by simp [ones]]
      have h0 : 0 ≤ (boff w:ℝ) := Rat.cast_nonneg.mpr (boff_nonneg w)
      linarith only [ih,h0]
    · have h : (boff (true::w) : ℝ) = (1+3*(boff w : ℝ))/2 := by norm_num [boff]; ring
      rw [h, show ones (true::w) = ones w+1 by simp [ones], pow_succ]
      linarith only [ih]

def Sparse (n k : ℕ) (e : ℝ) : Prop :=
  k ≤ 22 ∨ (0 < (n:ℝ)-2*k+2 ∧ (k:ℝ) ≤ 8192*e*((n:ℝ)-2*k+2))

theorem sparse_cost {n k : ℕ} {e : ℝ} (he : 0 ≤ e) (hk : k ≤ n) (hs : Sparse n k e) :
    (∑ w ∈ allWords n with ones w = k, nativeOver 8192 w) ≤ e * n.choose k := by
  rcases hs with hs|⟨hl,hr⟩
  · refine (sum_nonpos (fun w hw => ?_)).trans (by positivity)
    have h := offset_bound w
    rw [(mem_filter.mp hw).2] at h
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) hs
    rw [nativeOver, ite_eq_right (by linarith only [h,hh])]
  have hY : (∑ w ∈ allWords n with ones w = k, (boff w:ℝ)) ≤ below n k := by
    rw [sum_filter]
    exact sum_piece n k
  have hmul : (8192:ℝ)*(∑ w ∈ allWords n with ones w = k, nativeOver 8192 w) ≤
      below n k := by
    rw [mul_sum]
    refine (sum_le_sum (fun w _ => ?_)).trans hY
    rw [nativeOver]
    split
    · next ht => simpa only [mul_one] using ht.le
    rw [mul_zero]
    exact Rat.cast_nonneg.mpr (boff_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (8192:ℝ)*((n:ℝ)-2*k+2))
  calc
    _ = ((n:ℝ)-2*k+2)*(8192*(∑ w ∈ allWords n with ones w=k, nativeOver 8192 w)) := by ring
    _ ≤ k * (n.choose k:ℝ) :=
      (mul_le_mul_of_nonneg_left hmul hl.le).trans (below_bound hk)
    _ ≤ 8192*e*((n:ℝ)-2*k+2)*(n.choose k:ℝ) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by ring

theorem sparse_terminal {n j : ℕ} {a b e : ℝ} {pay : ℕ → ℝ}
    (hp : Pays pay) (ha : a < 0) (hb : 8192 ≤ b) (he : 0 ≤ e)
    (hs : ∀ k, k ≤ n → pay (j+k) ≠ 0 → Sparse n k e) :
    (1-e)*bin pay n j ≤ future pay n j a b := by
  rw [bin, future, nativeAvg, ← mul_div_assoc, mul_sum,
    ← sum_fiberwise_of_maps_to (s:=allWords n) (g:=ones) (t:=range (n+1))
      (fun _ hw => Kraw.ones_mem hw)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k hk => ?_) (by positivity)
  have hkn := mem_range_succ_iff.mp hk
  by_cases hz : pay (j+k) = 0
  · rw [hz, mul_zero, mul_zero]
    refine sum_nonneg fun w hw => ?_
    rw [event,(mem_filter.mp hw).2,hz,ite_self]
  have hf := sparse_cost he hkn (hs k hkn hz)
  refine le_trans (b := ∑ w ∈ allWords n with ones w = k,
    (1-nativeOver 8192 w) * pay (j+k)) ?_ ?_
  · rw [← sum_mul, sum_sub_distrib, sum_const, bin_card, nsmul_eq_mul, mul_one,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hp _).1
    linarith only [hf]
  refine sum_le_sum fun w hw => ?_
  have hl := ha.trans_le (Rat.cast_nonneg.mpr (boff_nonneg w))
  rw [event, (mem_filter.mp hw).2]
  by_cases hh : (boff w : ℝ) ≤ 8192
  · rw [ite_eq_left ⟨hl, hh.trans hb⟩, nativeOver, ite_eq_right (not_lt.mpr hh), sub_zero, one_mul]
  rw [nativeOver, ite_eq_left (lt_of_not_ge hh), sub_self, zero_mul]
  split
  · exact (hp _).1
  exact le_rfl

def Paid (n j : ℕ) (pay : ℕ → ℝ) (x : ℝ) : Prop :=
  x ≤ 0 ∨ x ≤ bin pay n j - 1/4096 ∨
  ∃ e : ℝ, 0 ≤ e ∧ x ≤ (1-e)*bin pay n j ∧
    ∀ k, k ≤ n → pay (j+k) ≠ 0 → Sparse n k e

theorem Paid.lower {n j : ℕ} {a b x : ℝ} {pay : ℕ → ℝ}
    (t : Paid n j pay x) (hp : Pays pay) (ha : a < 0) (hb : 8192 ≤ b) :
    x ≤ future pay n j a b := by
  rcases t with h|h|⟨e,he,h,hs⟩
  · exact h.trans (future_nonneg pay hp)
  · exact h.trans (future_terminal pay hp ha hb)
  exact h.trans (sparse_terminal hp ha hb he hs)

#print axioms below_bound
#print axioms sum_piece
#print axioms sparse_cost
#print axioms sparse_terminal
#print axioms Paid.lower

end
end CollatzLocal.Narrow.DensityRoute.Port.Seed
end

/-! Transport of the density integrated on the trimmed interval. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed
open Finset _root_.CollatzLocal.Five CollatzPosDens MeasureTheory CollatzPosDens.Level.FixedTime
noncomputable section

def bright : ℝ := 2961/4096

def headsAt (ξ : ℝ) (h L U : ℕ) : Finset BWord :=
  (allWords h).filter fun w => L ≤ ones w ∧ ones w ≤ U ∧
    ξ < (boff w : ℝ) ∧ (boff w : ℝ) ≤ ξ + 1/2^67 ∧
    headResidue 37 w = ↑address

def rawAt (ξ : ℝ) (h L U : ℕ) (pay : ℕ → ℝ) : ℝ :=
  scale * ∑ w ∈ headsAt ξ h L U, pay (ones w) / 2^h

theorem rawAt_center (h L U : ℕ) (pay : ℕ → ℝ) :
    rawAt center h L U pay = raw h L U pay := rfl

def trimPay (L U : ℕ) (pay : ℕ → ℝ) (i : ℕ) : ℝ :=
  if L ≤ i ∧ i ≤ U then pay i else 0

theorem trimPay_pays {L U : ℕ} {pay : ℕ → ℝ}
    (hp : ∀ i, L ≤ i → i ≤ U → 0 ≤ pay i ∧ pay i ≤ 1) :
    Pays (trimPay L U pay) := by
  intro i
  unfold trimPay
  split
  · next h => exact hp i h.1 h.2
  exact ⟨le_rfl,zero_le_one⟩

def stage (j : ℕ) : ℕ := 90+Nat.log 2 (3^j)

def width (j t : ℕ) : ℝ := 2^t/(2^67*3^j)

theorem stage_first : stage 37 = 148 := by rw [stage, ← Nat.log2_eq_log_two]; decide +kernel

theorem stage_mono : Monotone stage := by
  intro i j h
  exact Nat.add_le_add_left (Nat.log_mono_right (Nat.pow_le_pow_right (by decide) h)) _

theorem stage_room (j : ℕ) : 8192 ≤ width j (stage j) / 512 := by
  have hl : (3 : ℝ)^j ≤ 2 ^ (Nat.log 2 (3^j)+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) (3^j)).le
  rw [width, stage, pow_add, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  rw [pow_succ] at hl
  linarith only [hl]

structure Profile where
  d : ℕ → ℕ → ℝ → ℝ
  nn : ∀ j t x, 0 ≤ d j t x
  zero : ∀ j t x, x < 0 ∨ 8192 ≤ x → d j t x = 0
  integ : ∀ j t a b, IntervalIntegrable (d j t) volume a b

def Profile.mass (P : Profile) (j t : ℕ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, P.d j t x

def Profile.credit (P : Profile) (j t : ℕ) (a b : ℝ) : ℝ :=
  P.mass j t (a+(b-a)/512) (b-(b-a)/512)

structure Valid (P : Profile) (J h : ℕ) (pay : ℕ → ℝ) : Prop where
  low : 37 ≤ J
  date : stage J ≤ h
  last : ∀ t ≤ stage J, ∀ x, P.d J t x = 0
  step : ∀ j t, 37 ≤ j → j < J → j+30 ≤ t → t < stage j → ∀ x,
    P.d j t x ≤ P.d j (t+1) (2*x) + P.d (j+1) (t+1) ((2*x-1)/3) / 3
  fee : ∀ j, 37 ≤ j → j < J →
    Paid (h-stage j) j pay (P.mass j (stage j) 0 8192)

variable {P : Profile} {J h j t L U : ℕ} {pay : ℕ → ℝ} {a b : ℝ}

private theorem linear_integrable (P : Profile) (j t : ℕ)  (a b c k : ℝ) (hc : c ≠ 0) :
    IntervalIntegrable (fun x => P.d j t (c*x-k)) volume a b := by
  have h := ((P.integ j t (c*a-k) (c*b-k)).comp_sub_right k)
  rw [sub_add_cancel, sub_add_cancel] at h
  have hh := h.comp_mul_left (c := c)
  rw [mul_div_cancel_left₀ _ hc, mul_div_cancel_left₀ _ hc] at hh
  exact hh

theorem Valid.mass_step (hp : Valid P J h pay) (hj : 37 ≤ j) (hj' : j < J) (ht : j+30 ≤ t) (hs : t < stage j) {a b : ℝ} (hab : a ≤ b) :
    P.mass j t a b ≤ (P.mass j (t+1) (2*a) (2*b) +
      P.mass (j+1) (t+1) ((2*a-1)/3) ((2*b-1)/3)) / 2 := by
  have h0 := linear_integrable P j (t+1) a b 2 0 (by norm_num)
  simp only [sub_zero] at h0
  have h1 := (linear_integrable P (j+1) (t+1) a b (2/3) (1/3) (by norm_num)).div_const 3
  have he (x : ℝ) : (2/3)*x - 1/3 = (2*x-1)/3 := by ring
  refine (intervalIntegral.integral_mono hab (P.integ j t a b) (h0.add h1)
    (fun x => by dsimp only; rw [he]; exact hp.step j t hj hj' ht hs x)).trans ?_
  rw [intervalIntegral.integral_add h0 h1, intervalIntegral.integral_comp_mul_left _ (by norm_num),
    intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_sub _ (by norm_num), he, he]
  simp only [Profile.mass, smul_eq_mul]
  exact le_of_eq (by ring)

theorem vanish (j t : ℕ) {a b : ℝ} (hab : a ≤ b) (hout : b ≤ 0 ∨ 8192 ≤ a) :
    P.mass j t a b = 0 := by
  have he : Set.EqOn (P.d j t) (fun _ => 0) (Set.Ioo a b) := by
    intro x hx
    apply P.zero j t x
    rcases hout with h | h
    · exact Or.inl (hx.2.trans_le h)
    · exact Or.inr (h.trans hx.1.le)
  rw [Profile.mass, intervalIntegral.integral_congr_Ioo_of_le hab he]
  simp

theorem cap (j t : ℕ) {a b : ℝ} (hab : a ≤ b) :
    P.mass j t a b ≤ P.mass j t 0 8192 := by
  let l := min a 0
  let r := max b 8192
  have hl : l ≤ 0 := min_le_right _ _
  have hr : 8192 ≤ r := le_max_right _ _
  have h0 := intervalIntegral.integral_add_adjacent_intervals (P.integ j t l 0)
    (P.integ j t 0 8192)
  have h1 := intervalIntegral.integral_add_adjacent_intervals (P.integ j t l 8192)
    (P.integ j t 8192 r)
  have he : P.mass j t l r = P.mass j t 0 8192 := by
    change P.mass j t l 0 + P.mass j t 0 8192 = P.mass j t l 8192 at h0
    change P.mass j t l 8192 + P.mass j t 8192 r = P.mass j t l r at h1
    rw [← h1, ← h0, vanish (P:=P) j t hl (Or.inl le_rfl),
      vanish (P:=P) j t hr (Or.inr le_rfl), zero_add, add_zero]
  rw [← he]
  exact intervalIntegral.integral_mono_interval (min_le_left _ _) hab (le_max_left _ _)
    (Filter.Eventually.of_forall (P.nn j t)) (P.integ j t l r)



theorem Valid.at_stage (hp : Valid P J h pay) (hr : Pays pay)
    (hj : 37 ≤ j) (hu : j < J) (hw : b-a = width j (stage j)) :
    P.credit j (stage j) a b ≤ future pay (h - stage j) j a b := by
  have hh := stage_room j
  rw [← hw] at hh
  have hi : a+(b-a)/512 ≤ b-(b-a)/512 := by linarith
  unfold Profile.credit
  by_cases hc : a < 0 ∧ 8192 ≤ b
  · exact (cap _ _ hi).trans ((hp.fee j hj hu).lower hr hc.1 hc.2)
  have ho : b - (b-a)/512 ≤ 0 ∨ 8192 ≤ a+(b-a)/512 := by
    by_cases hv : a < 0
    · left
      have : b < 8192 := lt_of_not_ge fun hn => hc ⟨hv,hn⟩
      linarith
    right
    linarith
  rw [vanish _ _ hi ho]
  exact future_nonneg pay hr

theorem Valid.credit_step (hp : Valid P J h pay) (hj : 37 ≤ j)
    (hu : j < J) (ht : j+30 ≤ t) (hs : t < stage j) (hab : a ≤ b) :
    P.credit j t a b ≤ (P.credit j (t+1) (2*a) (2*b) +
      P.credit (j+1) (t+1) ((2*a-1)/3) ((2*b-1)/3))/2 := by
  have hi : a+(b-a)/512 ≤ b-(b-a)/512 := by linarith
  refine (hp.mass_step hj hu ht hs hi).trans_eq ?_
  unfold Profile.credit
  congr 3 <;> ring

theorem Valid.lower (hp : Valid P J h pay) (hr : Pays pay)
    (hj : 37 ≤ j) (hu : j ≤ J) (ht : j+30 ≤ t) (hs : t ≤ stage j)
    (hw : b-a = width j t) :
    P.credit j t a b ≤ future pay (h-t) j a b := by
  have hl := (hs.trans (stage_mono hu)).trans hp.date
  suffices ∀ n j t, t+n = h → 37 ≤ j → j ≤ J → j+30 ≤ t → t ≤ stage j →
      ∀ a b, b-a = width j t →
        P.credit j t a b ≤ future pay n j a b from
    this (h-t) j t (Nat.add_sub_of_le hl) hj hu ht hs a b hw
  intro n
  induction n with
  | zero =>
    intro i u he hi hv _hmin hs l r ha
    have hd := (stage_mono hv).trans hp.date
    have hu : u = stage i := by omega
    have hc : h-stage i = 0 := by omega
    subst u
    by_cases hij : i = J
    · have hz : P.d i (stage i) = fun _ => 0 := by rw [hij]; exact funext (hp.last _ le_rfl)
      rw [Profile.credit, Profile.mass, hz]
      simpa using future_nonneg pay (n:=0) (j:=i) (a:=l) (b:=r) hr
    simpa only [hc] using hp.at_stage hr hi (lt_of_le_of_ne hv hij) ha
  | succ n ih =>
    intro i u he hi hv hmin hcut l r ha
    by_cases hh : i = J
    · subst i
      have hz : P.d J u = fun _ => 0 := funext (hp.last _ hcut)
      rw [Profile.credit, Profile.mass, hz]
      simpa using future_nonneg pay (n:=n+1) (j:=J) (a:=l) (b:=r) hr
    have hi' : i < J := by omega
    rcases hcut.eq_or_lt with ht'|ht'
    · subst u
      simpa only [show h-stage i = n+1 by omega] using hp.at_stage hr hi hi' ha
    have hab : l ≤ r := sub_nonneg.mp ((show 0 ≤ width i u by unfold width; positivity).trans_eq ha.symm)
    refine (hp.credit_step hi hi' hmin ht' hab).trans ?_
    rw [future_step]
    refine div_le_div_of_nonneg_right (add_le_add
      (ih i (u+1) (by omega) hi hv (by omega) ht' _ _ ?_)
      (ih (i+1) (u+1) (by omega) (by omega) hi' (by omega)
        (Nat.le_trans ht' (stage_mono (Nat.le_succ i))) _ _ ?_)) (by norm_num)
    · rw [show 2*r-2*l = 2*(r-l) by ring,ha,width,width,pow_succ]
      ring
    · rw [show (2*r-1)/3 - (2*l-1)/3 = 2/3*(r-l) by ring,ha,width,width,pow_succ,pow_succ]
      ring


def left (ξ : ℝ) (u : BWord) : ℝ :=
  ((ξ-(boff u:ℝ))*2^u.length)/3^37

def right (ξ : ℝ) (u : BWord) : ℝ := left ξ u + width 37 u.length

def ext (ξ : ℝ) (h L U : ℕ) (u : BWord) : Finset BWord :=
  (allWords (h-u.length)).filter fun v =>
    (L ≤ ones (u++v) ∧ ones (u++v) ≤ U) ∧
    ξ < (boff (u++v):ℝ) ∧ (boff (u++v):ℝ) ≤ ξ + 1/2^67

structure Prefixes (A : Finset BWord) : Prop where
  spec : ∀ u ∈ A, 67 ≤ u.length ∧ u.length ≤ 138 ∧ ones u = 37 ∧
    u.getLast? = some true ∧ headResidue 37 u = ↑address

theorem Prefixes.free {A : Finset BWord} (p : Prefixes A) : BPrefixFree A :=
  seed_prefix_free (k:=37) fun u hu =>
    ⟨(p.spec u hu).2.2.1,(p.spec u hu).2.2.2.1⟩

theorem branch {u : BWord} (ho : ones u = 37) (ξ : ℝ) (v : BWord) :
    (ξ < (boff (u++v):ℝ) ∧ (boff (u++v):ℝ) ≤ ξ+1/2^67) ↔
      left ξ u < (boff v:ℝ) ∧ (boff v:ℝ) ≤ right ξ u := by
  have he : (2:ℝ)^u.length*(boff (u++v):ℝ) =
      2^u.length*(boff u:ℝ)+3^37*(boff v:ℝ) := by
    rw [boff_append, Rat.cast_add, Rat.cast_mul, bwt, Rat.cast_div, Rat.cast_pow, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_ofNat, ho, mul_add, ← mul_assoc,
      mul_div_cancel₀ _ (by positivity)]
  have hp : (0:ℝ)<2^u.length := by positivity
  rw [← mul_lt_mul_iff_right₀ hp, ← mul_le_mul_iff_right₀ hp, he, right, left, width]
  constructor <;> intro hz <;> constructor <;> linarith only [hz.1,hz.2]

private theorem test_eq (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (hh : b ↔ c) (z d : ℝ) :
    (if a ∧ b then z/d else 0) = (if c then (if a then z else 0) else 0)/d := by
  by_cases hc : c <;> by_cases ha : a <;> simp [hh, ha, hc]

theorem ext_sum (ξ : ℝ) (h L U : ℕ) (pay : ℕ → ℝ) {u : BWord}
    (ho : ones u = 37) (hl : u.length ≤ h) :
    (∑ v ∈ ext ξ h L U u, pay (ones (u++v))/2^h) =
      future (trimPay L U pay) (h-u.length) 37 (left ξ u) (right ξ u) / 2^u.length := by
  rw [future,nativeAvg,div_div, ← pow_add,Nat.sub_add_cancel hl, sum_div,ext,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [event,trimPay]
  simp only [ones_append,ho]
  exact test_eq _ _ _ (branch ho ξ v) _ _


def amount (P : Profile) (ξ : ℝ) (A : Finset BWord) : ℝ :=
  scale * ∑ u ∈ A, P.credit 37 u.length (left ξ u) (right ξ u)/2^u.length

theorem Valid.amount_le {A : Finset BWord} (ξ : ℝ) (pa : Prefixes A)
    (hp : Valid P J h (trimPay L U pay))
    (hw : ∀ i, L ≤ i → i ≤ U → 0 ≤ pay i ∧ pay i ≤ 1) :
    amount P ξ A ≤ rawAt ξ h L U pay := by
  have hd := (stage_mono hp.low).trans hp.date
  rw [stage_first] at hd
  have hsub : (A.biUnion fun u => (ext ξ h L U u).image fun v => u++v) ⊆
      headsAt ξ h L U := by
    intro w hx
    obtain ⟨u,hu,him⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp him
    obtain ⟨_,ht,ho,_,hr⟩ := pa.spec u hu
    rw [ext,mem_filter,mem_allWords] at hv
    rw [headsAt,mem_filter,mem_allWords,List.length_append,hv.1,
      Nat.add_sub_of_le (by omega : u.length ≤ h),headResidue_append_low ho.ge,hr]
    exact ⟨rfl,hv.2.1.1,hv.2.1.2,hv.2.2.1,hv.2.2.2,rfl⟩
  unfold amount rawAt
  apply mul_le_mul_of_nonneg_left _ scale_pos.le
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun w hw' _ => ?_))
  · rw [seed_prefix_sum pa.free]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨hl,ht,ho,_,_⟩ := pa.spec u hu
    rw [ext_sum ξ h L U pay ho (by omega)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact hp.lower (trimPay_pays hw) (le_refl _) hp.low hl
      (by rw [stage_first]; omega) (by rw [right,add_sub_cancel_left])
  · rw [headsAt,mem_filter] at hw'
    exact div_nonneg (hw _ hw'.2.1 hw'.2.2.1).1 (by positivity)

theorem seed_mass {A : Finset BWord} {ξ m : ℝ} (pa : Prefixes A)
    (hp : Valid P J h (trimPay L U pay))
    (hw : ∀ i, L ≤ i → i ≤ U → 0 ≤ pay i ∧ pay i ≤ 1)
    (hm : m ≤ amount P ξ A) :
    m ≤ rawAt ξ h L U pay :=
  hm.trans (hp.amount_le ξ pa hw)

#print axioms rawAt_center
#print axioms stage_room
#print axioms Valid.lower
#print axioms branch
#print axioms ext_sum
#print axioms Valid.amount_le
#print axioms seed_mass
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed
end

/-! A finite grid certificate. Each column records a profile already multiplied
by its integer conditional weight. A sentinel cell records zero outside the grid. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed
open Finset MeasureTheory CollatzPosDens.Level.FixedTime
noncomputable section


def update (a b p q : ℕ) : ℕ :=
  let v := if a ≤ b then a + q*(b-a)/2^22 else b+p*(a-b)/2^22
  v * 9998157 / 10000000

private theorem rounded {a d q m x y : ℕ}
    (h : 9998157*m ≤ 10000000*(x+y)) (hb : 9998157*q*m ≤ 10000000*2^22*y) :
    m * ((a+q*d/2^22)*9998157/10000000) ≤ x*a+y*(a+d) := by
  have h1 := Nat.div_mul_le_self ((a+q*d/2^22)*9998157) 10000000
  have h2 := Nat.div_mul_le_self (q*d) (2^22)
  have h3 := Nat.mul_le_mul_left (2^22*m) h1
  have h4 := Nat.mul_le_mul_left (9998157*m) h2
  have h5 := Nat.mul_le_mul_left (a*2^22) h
  have h6 := Nat.mul_le_mul_left d hb
  linarith only [h3,h4,h5,h6]

/-- The integer update needs separate one-sided probability bounds and
the transfer inequality. It never needs the rounded probabilities to add to one. -/
theorem update_valid {a b p q m x y u v z : ℕ}
    (h : 9998157*m ≤ 10000000*(x+y))
    (hp : 9998157*p*m ≤ 10000000*2^22*x)
    (hq : 9998157*q*m ≤ 10000000*2^22*y)
    (hu : a ≤ u) (hv : b ≤ v) (hz : z ≤ update a b p q) :
    m*z ≤ x*u+y*v := by
  refine (Nat.mul_le_mul_left m hz).trans (le_trans ?_ (Nat.add_le_add
    (Nat.mul_le_mul_left x hu) (Nat.mul_le_mul_left y hv)))
  unfold update
  split
  · next hab =>
      simpa only [Nat.add_sub_of_le hab] using
        (rounded (a:=a) (d:=b-a) h hq)
  · next hab =>
      have hba := le_of_not_ge hab
      rw [Nat.add_comm x y] at h
      rw [Nat.add_comm (x*a) (y*b)]
      simpa only [Nat.add_sub_of_le hba] using
        (rounded (a:=b) (d:=a-b) h hp)

structure Mesh where
  size : ℕ
  x : ℕ → ℝ
  denom : ℕ
  value : ℕ → ℕ → ℕ → ℕ
  start : x 0 = 0
  stop : x size = 8192
  asc : ∀ i < size, x i < x (i+1)
  pos : 0 < denom

namespace Mesh

variable (D : Mesh)

def z (j t i : ℕ) : ℕ := if i < D.size then D.value j t i else 0
def height (j t i : ℕ) : ℝ := D.z j t i / (D.denom : ℝ)
def layer (j t : ℕ) : ℝ → ℝ :=
  ∑ i ∈ range D.size, (Set.Ico (D.x i) (D.x (i+1))).indicator (fun _ => D.height j t i)

theorem integ (j t : ℕ) (a b : ℝ) :
    IntervalIntegrable (D.layer j t) volume a b := by
  apply IntervalIntegrable.sum
  intro i _
  constructor
  · exact ((intervalIntegrable_const (c:=D.height j t i) (a:=a) (b:=b)
      (μ:=volume)).1.indicator measurableSet_Ico)
  · exact ((intervalIntegrable_const (c:=D.height j t i) (a:=a) (b:=b)
      (μ:=volume)).2.indicator measurableSet_Ico)

theorem mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ D.size) :
    D.x i ≤ D.x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (D.asc _ hj).le

theorem locate {r : ℝ} (hl : 0 ≤ r) (hr : r < 8192) :
    ∃ i < D.size, D.x i ≤ r ∧ r < D.x (i+1) := by
  have hs : ∀ n ≤ D.size, r < D.x n → ∃ i < n, D.x i ≤ r ∧ r < D.x (i+1) := by
    intro n
    induction n with
    | zero =>
      intro _ h
      rw [D.start] at h
      exact (not_lt.mpr hl h).elim
    | succ n ih =>
      intro hn h
      rcases le_or_gt (D.x n) r with h0 | h0
      · exact ⟨n, Nat.lt_succ_self _, h0, h⟩
      obtain ⟨i,hi,h1,h2⟩ := ih (by omega) h0
      exact ⟨i, by omega, h1, h2⟩
  exact hs D.size le_rfl (D.stop.symm ▸ hr)

theorem panel {i : ℕ} (j t : ℕ) (hi : i < D.size)
    {r : ℝ} (hl : D.x i ≤ r) (hr : r < D.x (i+1)) :
    D.layer j t r = D.height j t i := by
  rw [layer, Finset.sum_apply, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · exact Set.indicator_of_mem
      (show r ∈ Set.Ico (D.x i) (D.x (i+1)) from ⟨hl,hr⟩) _
  intro j hj hne
  apply Set.indicator_of_notMem
  intro hm
  have hu := mem_range.mp hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge ((D.mono h hi.le).trans hl)) hm.2
  · exact (not_lt_of_ge ((D.mono h hu.le).trans hm.1)) hr

theorem outside (j t : ℕ)
    {r : ℝ} (hr : r < 0 ∨ 8192 ≤ r) : D.layer j t r = 0 := by
  rw [layer, Finset.sum_apply]
  refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
  intro hm
  have hu := mem_range.mp hi
  rcases hr with h | h
  · have hh := D.mono (Nat.zero_le i) hu.le
    rw [D.start] at hh
    exact (not_lt_of_ge (hh.trans hm.1)) h
  · have hh := D.mono (Nat.succ_le_of_lt hu) le_rfl
    rw [D.stop] at hh
    exact (not_lt_of_ge (hh.trans h)) hm.2


def profile : Profile where
  d := D.layer
  nn := by
    intro j t r
    by_cases h : r < 0 ∨ 8192 ≤ r
    · rw [D.outside _ _ h]
    push Not at h
    obtain ⟨i,hi,hl,hr⟩ := D.locate h.1 h.2
    rw [D.panel _ _ hi hl hr,height]
    positivity
  zero := fun j t _ h => D.outside j t h
  integ := D.integ

def meets (a b : ℝ) (i : ℕ) : Prop :=
  (i < D.size ∧ D.x i < b ∧ a < D.x (i+1)) ∨ (i = D.size ∧ (a < 0 ∨ 8192 < b))

theorem represent {a b r : ℝ} (ha : a ≤ r) (hb : r < b) (j t : ℕ) :
    ∃ i ≤ D.size, D.meets a b i ∧ D.layer j t r = D.height j t i := by
  by_cases h : r < 0 ∨ 8192 ≤ r
  · refine ⟨D.size,le_rfl,Or.inr ⟨rfl, ?_⟩,?_⟩
    · rcases h with h|h
      · exact Or.inl (ha.trans_lt h)
      exact Or.inr (h.trans_lt hb)
    rw [D.outside _ _ h,height,z,ite_eq_right (lt_irrefl _),Nat.cast_zero,zero_div]
  push Not at h
  obtain ⟨i,hi,hl,hr⟩ := D.locate h.1 h.2
  exact ⟨i,hi.le,Or.inl ⟨hi,hl.trans_lt hb,ha.trans_lt hr⟩,D.panel _ _ hi hl hr⟩

def Branches (j t : ℕ) : Prop :=
  ∀ i < D.size, ∀ u ≤ D.size, ∀ v ≤ D.size,
    D.meets (2*D.x i) (2*D.x (i+1)) u →
    D.meets ((2*D.x i-1)/3) ((2*D.x (i+1)-1)/3) v →
    3*D.z j t i ≤ 3*D.z j (t+1) u + D.z (j+1) (t+1) v

theorem branches_sound {j t : ℕ} (ok : D.Branches j t) (r : ℝ) :
    D.layer j t r ≤ D.layer j (t+1) (2*r) + D.layer (j+1) (t+1) ((2*r-1)/3)/3 := by
  by_cases h : r < 0 ∨ 8192 ≤ r
  · rw [D.outside _ _ h]
    exact add_nonneg (D.profile.nn _ _ _) (div_nonneg (D.profile.nn _ _ _) (by norm_num))
  push Not at h
  obtain ⟨i,hi,hl,hr⟩ := D.locate h.1 h.2
  obtain ⟨u,hu,mu,ea⟩ := D.represent
    (show 2*D.x i ≤ 2*r by linarith) (show 2*r < 2*D.x (i+1) by linarith) j (t+1)
  obtain ⟨v,hv,mv,eb⟩ := D.represent
    (show (2*D.x i-1)/3 ≤ (2*r-1)/3 by linarith)
    (show (2*r-1)/3 < (2*D.x (i+1)-1)/3 by linarith) (j+1) (t+1)
  have hs : 3*(D.z j t i:ℝ) ≤ 3*D.z j (t+1) u + D.z (j+1) (t+1) v := by
    exact_mod_cast ok i hi u hu v hv mu mv
  have hp : 0 < (D.denom:ℝ) := Nat.cast_pos.mpr D.pos
  rw [D.panel j t hi hl hr,ea,eb,height,height,height]
  field_simp
  linarith only [hs]


def accum (j t i : ℕ) : ℝ :=
  ∑ k ∈ range i, (D.x (k+1)-D.x k)*D.height j t k

theorem partial_cell (j t : ℕ) {i : ℕ} (hi : i < D.size)
    {r : ℝ} (ha : D.x i ≤ r) (hb : r ≤ D.x (i+1)) :
    (∫ s in D.x i..r, D.layer j t s) = (r-D.x i)*D.height j t i := by
  have he : Set.EqOn (D.layer j t) (fun _ => D.height j t i) (Set.Ioo (D.x i) r) :=
    fun _ hx => D.panel j t hi hx.1.le (hx.2.trans_le hb)
  rw [intervalIntegral.integral_congr_Ioo_of_le ha he, intervalIntegral.integral_const, smul_eq_mul]

theorem accum_integral (j t : ℕ) {i : ℕ} (hi : i ≤ D.size) :
    (∫ s in (0:ℝ)..D.x i, D.layer j t s) = D.accum j t i := by
  induction i with
  | zero => rw [D.start,intervalIntegral.integral_same,accum,sum_range_zero]
  | succ i ih =>
    have hl : i < D.size := hi
    rw [← intervalIntegral.integral_add_adjacent_intervals (D.integ j t 0 (D.x i))
      (D.integ j t _ _), ih hl.le, D.partial_cell j t hl (D.asc _ hl).le le_rfl,
      accum,accum,sum_range_succ]

def Reads (j t : ℕ) (r y : ℝ) : Prop :=
  (r ≤ 0 ∧ y = 0) ∨ (8192 ≤ r ∧ y = D.accum j t D.size) ∨
    ∃ i < D.size, D.x i ≤ r ∧ r ≤ D.x (i+1) ∧
      y = D.accum j t i + (r-D.x i)*D.height j t i

theorem read_integral {j t : ℕ} {r y : ℝ} (hr : D.Reads j t r y) :
    (∫ s in (0:ℝ)..r, D.layer j t s) = y := by
  rcases hr with ⟨h,rfl⟩|⟨h,rfl⟩|⟨i,hi,ha,hb,rfl⟩
  · rw [intervalIntegral.integral_symm]
    have h0 : (∫ s in r..(0:ℝ), D.layer j t s) = 0 :=
      vanish (P:=D.profile) j t h (Or.inl le_rfl)
    rw [h0,neg_zero]
  · have hz : (∫ s in (8192:ℝ)..r, D.layer j t s) = 0 :=
      vanish (P:=D.profile) j t h (Or.inr le_rfl)
    have hl := D.accum_integral j t (le_refl D.size)
    rw [D.stop] at hl
    rw [← intervalIntegral.integral_add_adjacent_intervals (D.integ j t 0 8192)
      (D.integ j t _ _), hz,add_zero,hl]
  rw [← intervalIntegral.integral_add_adjacent_intervals (D.integ j t 0 (D.x i))
    (D.integ j t _ _), D.accum_integral j t hi.le,D.partial_cell j t hi ha hb]

def Receipts (J h : ℕ) (pay : ℕ → ℝ) : Prop :=
  37 ≤ J ∧ stage J ≤ h ∧
  (∀ t ≤ stage J, ∀ i < D.size, D.z J t i = 0) ∧
  (∀ j, 37 ≤ j → j < J → ∀ t, j+30 ≤ t → t < stage j → D.Branches j t) ∧
  ∀ j, 37 ≤ j → j < J → Paid (h-stage j) j pay (D.accum j (stage j) D.size)

theorem valid {J h : ℕ} {pay : ℕ → ℝ} (r : D.Receipts J h pay) :
    Valid D.profile J h pay := by
  obtain ⟨hl,hd,hz,hs,hc⟩ := r
  refine ⟨hl,hd,?_,fun j t hj hu ht hi => D.branches_sound (hs j hj hu t ht hi),?_⟩
  · intro t ht x
    change D.layer J t x = 0
    by_cases h : x < 0 ∨ 8192 ≤ x
    · exact D.outside _ _ h
    push Not at h
    obtain ⟨i,hi,ha,hb⟩ := D.locate h.1 h.2
    rw [D.panel _ _ hi ha hb,height,hz t ht i hi,Nat.cast_zero,zero_div]
  intro j hj hu
  have he := D.accum_integral j (stage j) (le_refl D.size)
  rw [D.stop] at he
  change Paid _ _ _ (∫ x in (0:ℝ)..8192, D.layer j (stage j) x)
  rw [he]
  exact hc j hj hu


def Sets (ξ : ℝ) (A : Finset BWord) (l r : BWord → ℝ) : Prop :=
  ∀ u ∈ A, D.Reads 37 u.length (left ξ u + width 37 u.length/512) (l u) ∧
    D.Reads 37 u.length (right ξ u - width 37 u.length/512) (r u)

theorem amount_eq {A : Finset BWord} {ξ : ℝ} {l r : BWord → ℝ}
    (hs : D.Sets ξ A l r) :
    amount D.profile ξ A = scale * ∑ u ∈ A, (r u-l u)/2^u.length := by
  unfold amount
  congr 1
  refine sum_congr rfl fun u hu => ?_
  have he : right ξ u - left ξ u = width 37 u.length := by rw [right,add_sub_cancel_left]
  obtain ⟨ha,hb⟩ := hs u hu
  rw [Profile.credit,he,Profile.mass]
  change (∫ x in (left ξ u + width 37 u.length/512)..(right ξ u - width 37 u.length/512),
    D.layer 37 u.length x) / _ = _
  rw [← D.read_integral ha, ← D.read_integral hb,
    ← intervalIntegral.integral_add_adjacent_intervals (D.integ 37 u.length 0
      (left ξ u + width 37 u.length/512)) (D.integ 37 u.length _ _), add_sub_cancel_left]

theorem lower {J h L U : ℕ} {pay : ℕ → ℝ} {A : Finset BWord} {ξ m : ℝ}
    {l r : BWord → ℝ} (pa : Prefixes A)
    (hr : D.Receipts J h (trimPay L U pay)) (hs : D.Sets ξ A l r)
    (hw : ∀ i, L ≤ i → i ≤ U → 0 ≤ pay i ∧ pay i ≤ 1)
    (hm : m ≤ scale * ∑ u ∈ A, (r u-l u)/2^u.length) :
    m ≤ rawAt ξ h L U pay := by
  exact seed_mass pa (D.valid hr) hw (hm.trans_eq (D.amount_eq hs).symm)

end Mesh

#print axioms update_valid
#print axioms Mesh.branches_sound
#print axioms Mesh.valid
#print axioms Mesh.amount_eq
#print axioms Mesh.lower

end
end CollatzLocal.Narrow.DensityRoute.Port.Seed
end

/-! A maximal inequality for the guard after the initial real strip. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section


def safe : ℝ → BWord → Prop
  | a, [] => a ≤ 1
  | a, false::w => a ≤ 1 ∧ safe (a/2) w
  | a, true::w => a ≤ 1 ∧ safe (3*a/2) w

open scoped Classical in
def risk (a : ℝ) (w : BWord) : ℝ := if safe a w then 0 else 1

theorem risk_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    nativeAvg n (risk a) ≤ a := by
  classical
  induction n generalizing a with
  | zero =>
    simp only [nativeAvg, allWords, sum_singleton, pow_zero, div_one, risk]
    by_cases h : safe a []
    · rw [ite_eq_left h]
      exact ha
    rw [ite_eq_right h]
    rw [safe] at h
    exact (not_le.mp h).le
  | succ n ih =>
    by_cases h : a ≤ 1
    · have h0 : (fun w => risk a (false::w)) = risk (a/2) := by
        funext w
        simp only [risk,safe,h,true_and]
      have h1 : (fun w => risk a (true::w)) = risk (3*a/2) := by
        funext w
        simp only [risk,safe,h,true_and]
      rw [nativeAvg_step,h0,h1]
      linarith only [ih (a:=a/2) (by positivity),ih (a:=3*a/2) (by positivity)]
    have hu : nativeAvg (n+1) (risk a) ≤ nativeAvg (n+1) (fun _ => 1) :=
      nativeAvg_mono (fun _ _ => by unfold risk; split <;> norm_num)
    rw [nativeAvg_const] at hu
    linarith

theorem safe_start {a : ℝ} {w : BWord} (hs : safe a w) : a ≤ 1 := by
  cases w with
  | nil => exact hs
  | cons b w => cases b <;> exact hs.1

theorem safe_offset {a : ℝ} {w : BWord} (hs : safe a w) :
    a * (boff w:ℝ) ≤ (w.length:ℝ)/3 := by
  induction w generalizing a with
  | nil => simp [boff]
  | cons b w ih =>
    cases b
    · rw [safe] at hs
      have h0 : (boff (false::w):ℝ) = (boff w:ℝ)/2 := by norm_num [boff]; ring
      rw [h0,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [ih hs.2]
    · rw [safe] at hs
      have h1 : (boff (true::w):ℝ) = (1+3*(boff w:ℝ))/2 := by norm_num [boff]; ring
      rw [h1,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [ih hs.2,safe_start hs.2]

def factor (h i : ℕ) : ℝ := (3:ℝ)^i/2^h * 2^90

def chance (n l r i : ℕ) : ℝ :=
  nativeAvg n (fun v => if l ≤ i+ones v ∧ i+ones v ≤ r then 1 else 0)

theorem chance_bounds (n l r i : ℕ) :
    0 ≤ chance n l r i ∧ chance n l r i ≤ 1 := by
  unfold chance
  constructor
  · refine (nativeAvg_const n 0).symm.le.trans ?_
    exact nativeAvg_mono (fun _ _ => by split <;> norm_num)
  refine le_trans ?_ (nativeAvg_const n 1).le
  exact nativeAvg_mono (fun _ _ => by split <;> norm_num)

open scoped Classical in
def allowed (h n l r : ℕ) (u : BWord) : Finset BWord :=
  (allWords n).filter fun v => (l ≤ ones u + ones v ∧ ones u + ones v ≤ r) ∧
    safe (factor h (ones u)) v

def guarded (ξ : ℝ) (h L U n l r : ℕ) : Finset BWord :=
  (headsAt ξ h L U).biUnion fun u => (allowed h n l r u).image fun v => u++v

def fee (h L U : ℕ) : ℝ := 0.751 * ∑ i ∈ Icc L U, factor h i


variable {ξ : ℝ} {h L U n l r : ℕ} {w : BWord}

theorem headsAt_mem :
    w ∈ headsAt ξ h L U ↔ w.length=h ∧ L ≤ ones w ∧ ones w ≤ U ∧
      ξ < (boff w:ℝ) ∧ (boff w:ℝ) ≤ ξ+1/2^67 ∧ headResidue 37 w = ↑address := by
  rw [headsAt,mem_filter,mem_allWords]

theorem count_cap (ht : 136 ≤ h) (i : ℕ) :
    scale * bmass ((headsAt ξ h L U).filter fun w => ones w = i) ≤ 0.751 := by
  let A := (headsAt ξ h L U).filter fun w => ones w = i
  have hm (w : BWord) (hw : w ∈ A) :
      w.length = h ∧ ones w = i ∧ ξ ≤ (boff w:ℝ) ∧ (boff w:ℝ) ≤ ξ + 1/2^67 := by
    obtain ⟨hw,hi⟩ := mem_filter.mp hw
    obtain ⟨hl,_,_,ha,hb,_⟩ := headsAt_mem.mp hw
    exact ⟨hl,hi,ha.le,hb⟩
  have hc := head_strip_mass (n:=37) (α:=fun _ => 1) (b:=1/2^67)
    (by positivity) hm (fun _ _ => le_rfl) (↑address)
  have he : scale*bmass A =
      scale/2^h * ∑ w ∈ A, if headResidue 37 w = ↑address then (1:ℝ) else 0 := by
    rw [bmass,mul_sum,mul_sum]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨hl,_,_,_,_,ha⟩ := headsAt_mem.mp (mem_filter.mp hu).1
    rw [hl,ite_eq_left ha,div_eq_mul_inv,mul_one]
  rw [he]
  refine (mul_le_mul_of_nonneg_left hc (by unfold scale; positivity)).trans ?_
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht
  rw [scale]
  field_simp
  linarith only [hp]

theorem guarded_shape (hw : w ∈ guarded ξ h L U n l r) (hn : n ≤ 3000) :
    w.length = h+n ∧ l ≤ ones w ∧ ones w ≤ r ∧
    ξ ≤ (boff w:ℝ) ∧ (boff w:ℝ) ≤ ξ + 1/2^67 + 1/2^79 - 500/2^100 := by
  classical
  obtain ⟨u,hu,him⟩ := mem_biUnion.mp hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp him
  obtain ⟨hl,_,_,ha,hb,_⟩ := headsAt_mem.mp hu
  rw [allowed,mem_filter,mem_allWords] at hv
  obtain ⟨hlen,⟨hmin,hmax⟩,hs⟩ := hv
  have hc := safe_offset hs
  rw [factor,hlen] at hc
  have hu0 : 0 ≤ (boff v:ℝ) := Rat.cast_nonneg.mpr (boff_nonneg v)
  have ht : (n:ℝ) ≤ 3000 := by exact_mod_cast hn
  rw [List.length_append,hl,hlen,ones_append,boff_append,Rat.cast_add,Rat.cast_mul,bwt,
    Rat.cast_div,Rat.cast_pow,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_ofNat,hl]
  refine ⟨rfl,hmin,hmax,ha.le.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  linarith only [ht,hb,hc]

theorem allowed_mass (h n l r : ℕ) (u : BWord) :
    chance n l r (ones u) ≤ bmass (allowed h n l r u) + factor h (ones u) := by
  classical
  let f (v : BWord) : ℝ := if (l ≤ ones u+ones v ∧ ones u+ones v ≤ r) ∧
      safe (factor h (ones u)) v then 1 else 0
  have hq : bmass (allowed h n l r u) = nativeAvg n f := by
    rw [bmass,allowed,sum_filter,nativeAvg,sum_div]
    refine sum_congr rfl fun v hv => ?_
    rw [mem_allWords.mp hv]
    unfold f
    split <;> simp
  rw [hq]
  refine le_trans ?_ (add_le_add le_rfl (risk_le (a:=factor h (ones u)) (by unfold factor; positivity) n))
  rw [chance,nativeAvg,nativeAvg,nativeAvg,← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun v _ => ?_) (by positivity)
  unfold f risk
  by_cases h1 : l ≤ ones u + ones v ∧ ones u + ones v ≤ r <;>
    by_cases h2 : safe (factor h (ones u)) v <;> simp [h1,h2]


theorem guard_cost (ht : 136 ≤ h) :
    scale*(∑ u ∈ headsAt ξ h L U, factor h (ones u)/2^h) ≤ fee h L U := by
  have hi (w : BWord) (hw : w ∈ headsAt ξ h L U) :
      ones w ∈ Icc L U := by
    obtain ⟨_,hl,hu,_⟩ := headsAt_mem.mp hw
    exact mem_Icc.mpr ⟨hl,hu⟩
  rw [← sum_fiberwise_of_maps_to (s:=headsAt ξ h L U) (g:=ones) hi,mul_sum,fee,mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (count_cap (ξ:=ξ) (L:=L) (U:=U) ht i) (by unfold factor; positivity))
  rw [bmass,mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  rw [he,(headsAt_mem.mp hu).1,div_eq_mul_inv,mul_comm]

theorem guarded_lower (ht : 136 ≤ h) :
    rawAt ξ h L U (chance n l r) - fee h L U ≤ scale * bmass (guarded ξ h L U n l r) := by
  have hf : BPrefixFree (headsAt ξ h L U) :=
    bPrefixFree_of_length (n:=h) (fun _ hw => (headsAt_mem.mp hw).1)
  rw [sub_le_iff_le_add,rawAt,guarded,bmass,seed_prefix_sum hf]
  refine le_trans ?_ (add_le_add le_rfl (guard_cost (ξ:=ξ) ht))
  rw [← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ scale_pos.le
  refine sum_le_sum fun u hu => ?_
  refine (div_le_div_of_nonneg_right (allowed_mass h n l r u) (by positivity)).trans_eq ?_
  rw [add_div,bmass,sum_div]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [List.length_append,(headsAt_mem.mp hu).1,pow_add,mul_inv,div_eq_mul_inv,mul_comm]

#print axioms risk_le
#print axioms safe_offset
#print axioms count_cap
#print axioms guarded_shape
#print axioms allowed_mass
#print axioms guard_cost
#print axioms guarded_lower

end
end CollatzLocal.Narrow.DensityRoute.Port.Seed
end

/-! Eight window probabilities and the projected mean on the native cylinder. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section


set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2500

def rest (h : ℕ) (k : Fin 8) : ℕ := (Calendar.first k).date - h

def slot (h : ℕ) (k : Fin 8) : ℕ → ℝ :=
  chance (rest h k) (Calendar.first k).low (Calendar.first k).high

def clock (h i : ℕ) : ℝ := (∑ k, slot h k i)/8

def family (ξ : ℝ) (h L U : ℕ) (k : Fin 8) : Finset BWord :=
  guarded ξ h L U (rest h k) (Calendar.first k).low (Calendar.first k).high

def signal (ξ : ℝ) (h L U : ℕ) (z : ResidueGroup 1560) : ℝ :=
  (1/8)*∑ k, Active.scale * refHead 1560 (family ξ h L U k) z

theorem clock_bounds (h i : ℕ) : 0 ≤ clock h i ∧ clock h i ≤ 1 := by
  have hb (k : Fin 8) : 0 ≤ slot h k i ∧ slot h k i ≤ 1 := chance_bounds .. 
  unfold clock
  refine ⟨div_nonneg (sum_nonneg fun k _ => (hb k).1) (by norm_num),?_⟩
  have hu : (∑ k, slot h k i) ≤ ∑ _k : Fin 8, (1:ℝ) :=
    sum_le_sum fun k _ => (hb k).2
  norm_num at hu
  linarith only [hu]

theorem clock_formula (n l r i : ℕ) :
    chance n l r i = (∑ k ∈ range (n+1), (n.choose k:ℝ) *
      (if l ≤ i+k ∧ i+k ≤ r then (1:ℝ) else 0))/2^n := by
  rw [chance,nativeAvg,Kraw.sum_words_count n
    (fun k => if l ≤ i+k ∧ i+k ≤ r then (1:ℝ) else 0)]

variable {ξ : ℝ} {h L U : ℕ}

theorem family_eligible (hx : 0 ≤ ξ) (hu : ξ ≤ 3/4) (ht : h ≤ 2665) (k : Fin 8) :
    Calendar.Eligible (Calendar.first k) ξ (family ξ h L U k) := by
  refine ⟨hx,hu,fun u hv => ?_⟩
  have hm : ∀ i, 2665 ≤ (Calendar.first i).date := by decide +kernel
  have hrest : rest h k ≤ 3000 := (Nat.sub_le _ _).trans (Calendar.first_bound k).2.le
  obtain ⟨h0,hh⟩ := guarded_shape hv hrest
  exact ⟨h0.trans (Nat.add_sub_of_le (ht.trans (hm k))),hh⟩

theorem pass (hx : 0 ≤ ξ) (hu : ξ ≤ 3/4) (ht : h ≤ 2665) {z : ℕ}
    (hs : 101611/10000 ≤ signal ξ h L U z) : Calendar.Pass z := by
  apply Calendar.pass_of_mean (family_eligible (L:=L) (U:=U) hx hu ht)
  rw [signal] at hs
  unfold Calendar.initial
  linarith only [hs]

theorem family_residue (hl : 37 ≤ L) (k : Fin 8) {w : BWord}
    (hw : w ∈ family ξ h L U k) :
    37 ≤ ones w ∧ ones w ≤ 1560 ∧ headResidue 37 w = ↑address := by
  have hr : rest h k ≤ 3000 := (Nat.sub_le _ _).trans (Calendar.first_bound k).2.le
  have htop := (guarded_shape hw hr).2.2.1.trans (Calendar.first_bound k).1.le
  obtain ⟨u,h0,h1⟩ := mem_biUnion.mp hw
  obtain ⟨v,_,rfl⟩ := mem_image.mp h1
  obtain ⟨_,hu,_,_,_,ha⟩ := headsAt_mem.mp h0
  exact ⟨by rw [ones_append]; omega,htop,(headResidue_append_low (hl.trans hu) v).trans ha⟩


theorem family_mean (hl : 37 ≤ L) (k : Fin 8) :
    proj 37 (fun x => Active.scale * refHead 1560 (family ξ h L U k) x) (↑address) =
      scale * bmass (family ξ h L U k) := by
  rw [proj_const_mul,refHead]
  unfold headLaw
  rw [proj_sum 37 _ (fun w => bT 1560 (1560-ones w) w (refDensity (1560-ones w))),bmass]
  simp only [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hlo,hhi,ha⟩ := family_residue hl k hw
  rw [proj_bT_low hlo (by omega : 1560-ones w+ones w ≤ 1560),residueReduction_natCast,ha,
    ite_eq_left rfl,residueAvg_refDensity,scale,Active.scale]
  ring

theorem lower_mean (hl : 37 ≤ L) (ht : 136 ≤ h) :
    rawAt ξ h L U (clock h) - fee h L U ≤
      proj 37 (signal ξ h L U) (↑address) := by
  have hs (k : Fin 8) :
      rawAt ξ h L U (slot h k) - fee h L U ≤
        proj 37 (fun z => Active.scale * refHead 1560 (family ξ h L U k) z) (↑address) := by
    rw [family_mean hl]
    exact guarded_lower ht
  have hw := sum_le_sum (s:=univ) (fun k _ => hs k)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat] at hw
  have he : (∑ k, rawAt ξ h L U (slot h k)) = 8*rawAt ξ h L U (clock h) := by
    unfold rawAt clock
    rw [← mul_sum,sum_comm,mul_left_comm (8:ℝ)]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_div]
    ring
  rw [he] at hw
  unfold signal
  rw [proj_const_mul,proj_sum 37 univ
      (fun k x => Active.scale * refHead 1560 (family ξ h L U k) x)]
  linarith only [hw]


def Row (ξ : ℝ) (h L U : ℕ) (M : ℝ) : Prop :=
  ∃ (D : Mesh) (A : Finset BWord) (J : ℕ) (l r : BWord → ℝ),
    Prefixes A ∧ D.Receipts J h (trimPay L U (clock h)) ∧ D.Sets ξ A l r ∧
    M ≤ scale * ∑ u ∈ A, (r u-l u)/2^u.length

theorem Row.mean {M : ℝ} (r : Row ξ h L U M) (hl : 37 ≤ L) (ht : 136 ≤ h) :
    M - fee h L U ≤ proj 37 (signal ξ h L U) (↑address) := by
  obtain ⟨D,A,J,l,r,ha,hr,hs,hm⟩ := r
  exact (sub_le_sub_right (D.lower ha hr hs (fun i _ _ => clock_bounds h i) hm)
    (fee h L U)).trans (lower_mean hl ht)

theorem Row.sum {M : ℝ} (r : Row ξ h L U M) (hl : 37 ≤ L) (ht : 136 ≤ h) :
    M - fee h L U ≤ ((3:ℝ)^1523)⁻¹ * ∑ v ∈ range (3^1523),
      signal ξ h L U (↑(address + 3^37*v : ℕ)) := by
  have hh := r.mean hl ht
  rw [select_proj_sum (by decide : 37 ≤ 1560)] at hh
  simpa only [Nat.cast_add] using hh

#print axioms clock_bounds
#print axioms clock_formula
#print axioms family_eligible
#print axioms pass
#print axioms family_residue
#print axioms family_mean
#print axioms lower_mean
#print axioms Row.mean
#print axioms Row.sum
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed
end


/-! Individual profile choices and the 38 distinct guard comparisons. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section


set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2500

/-- Each disjoint 37-mark word can choose its own stationary or Markov weight. -/
def Bundle (ξ : ℝ) (h L U : ℕ) (M : ℝ) : Prop :=
  ∃ (A : Finset BWord) (l r : BWord → ℝ), Prefixes A ∧
    (∀ u ∈ A, ∃ (D : Mesh) (J : ℕ), D.Receipts J h (trimPay L U (clock h)) ∧
      D.Sets ξ {u} l r) ∧ M ≤ scale * ∑ u ∈ A, (r u-l u)/2^u.length

variable {ξ M : ℝ} {h L U : ℕ}

theorem Row.bundle (s : Row ξ h L U M) : Bundle ξ h L U M := by
  obtain ⟨D,A,J,l,r,pa,hp,hs,hm⟩ := s
  refine ⟨A,l,r,pa,fun u hu => ⟨D,J,hp,?_⟩,hm⟩
  intro v hv
  rw [mem_singleton.mp hv]
  exact hs u hu

theorem Bundle.lower (s : Bundle ξ h L U M) (hd : 138 ≤ h) :
    M ≤ rawAt ξ h L U (clock h) := by
  obtain ⟨A,l,r,pa,hp,hm⟩ := s
  have hsub : (A.biUnion fun u => (ext ξ h L U u).image fun v => u++v) ⊆
      headsAt ξ h L U := by
    intro w hx
    obtain ⟨u,hu,him⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp him
    obtain ⟨_,ht,ho,_,hr⟩ := pa.spec u hu
    rw [ext,mem_filter,mem_allWords] at hv
    rw [headsAt,mem_filter,mem_allWords,List.length_append,hv.1,
      Nat.add_sub_of_le (by omega : u.length ≤ h),headResidue_append_low ho.ge,hr]
    exact ⟨rfl,hv.2.1.1,hv.2.1.2,hv.2.2.1,hv.2.2.2,rfl⟩
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ scale_pos.le)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun w _ _ => div_nonneg (clock_bounds _ _).1 (by positivity)))
  rw [seed_prefix_sum pa.free]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨D,J,hr,hs⟩ := hp u hu
  have he := D.amount_eq hs
  rw [amount,sum_singleton,sum_singleton] at he
  obtain ⟨hl,ht,ho,_,_⟩ := pa.spec u hu
  rw [ext_sum ξ h L U (clock h) ho (by omega),← mul_left_cancel₀ scale_pos.ne' he]
  have ok := D.valid hr
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact ok.lower (trimPay_pays (fun i _ _ => clock_bounds h i)) (le_refl _) ok.low hl
    (by rw [stage_first]; omega) (by rw [right,add_sub_cancel_left])

theorem Bundle.mean (s : Bundle ξ h L U M) (hl : 37 ≤ L) (hd : 138 ≤ h) :
    M - fee h L U ≤ proj 37 (signal ξ h L U) (↑address) :=
  (sub_le_sub_right (s.lower hd) _).trans (lower_mean hl (by omega))

theorem fee_eq (hh : L ≤ U) :
    fee h L U = (751:ℝ)*((3:ℝ)^(U+1)-3^L)*2^90/(2000*2^h) := by
  have hs : (∑ i ∈ Icc L U, (2:ℝ)*3^i) = (3:ℝ)^(U+1)-3^L := by
    refine Eq.trans (sum_congr rfl (g:=fun i => (3:ℝ)^(i+1)-3^i)
      (fun i _ => by rw [pow_succ]; ring)) ?_
    exact sum_Icc_sub hh (fun i => (3:ℝ)^i)
  rw [← mul_sum] at hs
  unfold fee factor
  rw [← sum_mul,← sum_div,← hs]
  field_simp
  ring

structure Datum where
  q : ℕ
  pin : ℕ
  h : ℕ
  lo : ℕ
  hi : ℕ
  last : ℕ
  mass : ℕ
  error : ℕ
  sigma : ℕ
  fine : ℕ

def datum (i : ℕ) : Datum :=
  ([
   ⟨220,1,426,93,209,212,12432170,42072168,1013949,91075⟩,
   ⟨230,1,442,101,219,222,13065202,37907707,987275,125144⟩,
   ⟨240,1,458,109,227,232,13050241,3795051,615645,140790⟩,
   ⟨240,1,458,109,228,232,13339344,11385153,748130,149272⟩,
   ⟨250,1,474,117,238,242,13835113,10258208,743416,168934⟩,
   ⟨260,1,490,125,245,253,13572105,342327,428481,166732⟩,
   ⟨260,1,490,125,247,253,14040548,3080938,624215,178986⟩,
   ⟨270,1,505,132,254,262,13914039,205628,380702,179509⟩,
   ⟨280,1,521,140,259,272,13138352,763,154566,150496⟩,
   ⟨280,1,521,140,262,272,13896369,20586,262665,179472⟩,
   ⟨280,1,521,140,266,272,14630919,1667466,543970,194452⟩,
   ⟨290,1,537,148,271,282,14091349,6183,205171,185376⟩,
   ⟨300,1,553,156,276,292,13381126,23,94034,158232⟩,
   ⟨300,1,553,156,279,292,14074355,619,145962,183627⟩,
   ⟨300,1,553,156,282,292,14596625,16713,246547,196327⟩,
   ⟨310,1,569,164,287,302,14057913,62,103895,181622⟩,
   ⟨320,1,585,172,294,312,13831311,3,80080,171595⟩,
   ⟨320,1,585,172,298,312,14564493,168,121279,193272⟩,
   ⟨320,1,585,172,302,312,15032912,13568,238857,198446⟩,
   ⟨330,1,601,180,305,323,14392448,6,88641,187129⟩,
   ⟨340,1,616,188,311,332,14110677,1,72897,176720⟩,
   ⟨340,1,616,188,314,332,14607503,4,86561,190163⟩,
   ⟨345,0,624,192,317,337,13422821,1,78181,131239⟩,
   ⟨345,0,624,192,320,337,13927298,10,97080,146725⟩,
   ⟨345,0,624,192,323,337,14108731,259,143505,146461⟩,
   ⟨350,1,632,196,322,342,14593230,1,78006,187626⟩,
   ⟨355,0,640,200,328,347,13971928,1,83296,147653⟩,
   ⟨355,0,640,200,331,347,14260284,26,105953,152591⟩,
   ⟨360,1,648,204,330,352,14579379,1,73232,185068⟩,
   ⟨370,0,664,212,340,362,13939992,1,75100,144156⟩,
   ⟨370,0,664,212,343,362,14290135,1,85199,152258⟩,
   ⟨370,0,664,212,346,362,14478429,23,106207,153334⟩,
   ⟨380,1,680,220,351,372,15089140,1,79198,188535⟩,
   ⟨390,0,696,228,359,382,14249376,1,76038,147856⟩,
   ⟨390,0,696,228,362,382,14453588,1,84143,150062⟩,
   ⟨400,0,711,235,366,392,14182997,1,73062,144974⟩,
   ⟨400,0,711,235,369,392,14414545,1,78556,148357⟩,
   ⟨420,0,743,251,385,400,14387056,1,74790,144785⟩
  ] : List Datum)[i]?.getD ⟨0,0,0,0,0,0,0,0,0,0⟩

def Datum.origin (d : Datum) : ℝ := if d.pin = 1 then center else bright

def Datum.valid (d : Datum) : Prop :=
  d.pin ≤ 1 ∧ d.h = cut d.q ∧ d.lo = d.h/2-120 ∧
  138 ≤ d.h ∧ d.h ≤ 2665 ∧ 37 ≤ d.lo ∧ d.lo ≤ d.hi ∧ d.hi < d.q ∧
  37 ≤ d.last ∧ d.last ≤ 400 ∧ 3^d.last < 2^(d.h-89) ∧
  (d.last = 400 ∨ 2^(d.h-89) ≤ 3^(d.last+1)) ∧
  751 * (3^(d.hi+1) - 3^d.lo) * 2^90 * 10^9 ≤ d.error * (2000 * 2^d.h)

instance (d : Datum) : Decidable d.valid := by unfold Datum.valid; infer_instance

theorem rows_checked : ∀ i < 38, (datum i).valid := by decide +kernel

theorem Datum.fee_ok (d : Datum) (hv : d.valid) :
    fee d.h d.lo d.hi ≤ (d.error:ℝ)/10^9 := by
  obtain ⟨_,_,_,_,_,_,hl,_,_,_,_,_,hc⟩ := hv
  have h : (751:ℝ) * (↑(3^(d.hi+1)-3^d.lo:ℕ):ℝ) * 2^90 * 10^9 ≤
      (d.error:ℝ)*(2000*2^d.h) := by exact_mod_cast hc
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide : 0<3)
    (hl.trans (Nat.le_succ d.hi))),Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [fee_eq hl, div_le_div_iff₀ (by positivity) (by positivity)]
  exact h

theorem Datum.origin_ok (d : Datum) : 0 ≤ d.origin ∧ d.origin ≤ 3/4 := by
  unfold Datum.origin
  split <;> norm_num [bright,center]

def Inputs : Prop :=
  ∀ i < 38, let d := datum i; Bundle d.origin d.h d.lo d.hi ((d.mass:ℝ)/10^6)

theorem Inputs.mean (p : Inputs) (i : ℕ) (hi : i < 38) :
    let d := datum i
    (d.mass:ℝ)/10^6 - (d.error:ℝ)/10^9 ≤
      proj 37 (signal d.origin d.h d.lo d.hi) (↑address) := by
  have hv := rows_checked i hi
  obtain ⟨_,_,_,ht,_,hl,_⟩ := hv
  exact (sub_le_sub_left ((datum i).fee_ok (rows_checked i hi)) _).trans ((p i hi).mean hl ht)

theorem datum_pass (i : ℕ) (hi : i < 38) {z : ℕ}
    (hs : let d := datum i
          101611/10000 ≤ signal d.origin d.h d.lo d.hi z) :
    Calendar.Pass z :=
  pass (datum i).origin_ok.1 (datum i).origin_ok.2 (rows_checked i hi).2.2.2.2.1 hs

#print axioms Bundle.lower
#print axioms Bundle.mean
#print axioms rows_checked
#print axioms Datum.fee_ok
#print axioms Inputs.mean
#print axioms datum_pass
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed
end
