module

public import Level.Count.Forecast.SuffixEval
public import Level.Count.Forecast.SuffixCalc

/-!
# Soundness of the simultaneous comparison

The lowest 1,343 bits of a packed field may be occupied. The top
bit detects a borrow through the field. Checking it both on the
product slice and on the difference rules out every carry.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Suffix.Vector
open Diagonal Five.Swap Orbit

private theorem halves {w x : ℕ} (hx : x < 2 ^ (w + 1)) (h : x &&& 2 ^ w = 0) :
    x < 2 ^ w := by
  have hp : 0 < (2 : ℕ) ^ w := by positivity
  rw [pow_succ] at hx
  by_contra! hle
  have he : x / 2 ^ w = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hv := congrArg (· / 2 ^ w) h
  rw [Nat.and_div_two_pow, he, Nat.div_self hp, Nat.zero_div] at hv
  contradiction

private theorem mask_implies {w x n j : ℕ}
    (h : x &&& (2 ^ w * copies (2 ^ (w + 1)) n) = 0) (hj : j < n) :
    atDigit (2 ^ (w + 1)) x j < 2 ^ w := by
  have hb : 1 < (2 : ℕ) ^ (w + 1) := Nat.one_lt_pow (by omega) (by decide)
  have hd : Radix (2 ^ (w + 1)) n (fun _ => 2 ^ w) :=
    fun _ _ => Nat.pow_lt_pow_right (by decide) (by omega)
  rw [copies_eq hb] at h
  have hv := congrArg (fun z => atDigit (2 ^ (w + 1)) z j) h
  have hc (z : ℕ) :
      atDigit (2 ^ (w + 1)) (x &&& z) j =
        atDigit (2 ^ (w + 1)) x j &&& atDigit (2 ^ (w + 1)) z j := by
    rw [atDigit, atDigit, atDigit, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]
  change atDigit (2 ^ (w + 1)) (x &&& vec (2 ^ (w + 1)) n (fun _ => 2 ^ w)) j =
    atDigit (2 ^ (w + 1)) 0 j at hv
  rw [hc, hd.get hj, show atDigit (2 ^ (w + 1)) 0 j = 0 by simp [atDigit]] at hv
  exact halves (Nat.mod_lt _ (by positivity)) hv

private theorem compare {w n x y : ℕ} (hlo : x ≤ y)
    (hhi : y < (2 ^ (w + 1)) ^ n)
    (ha : x &&& (2 ^ w * copies (2 ^ (w + 1)) n) = 0)
    (hb : (y - x) &&& (2 ^ w * copies (2 ^ (w + 1)) n) = 0)
    {j : ℕ} (hj : j < n) :
    atDigit (2 ^ (w + 1)) x j ≤ atDigit (2 ^ (w + 1)) y j := by
  let B := 2 ^ (w + 1)
  have bp : 0 < B := by unfold B; positivity
  let X := atDigit B x
  let Y := atDigit B (y - x)
  have hsmall : Radix B n (fun i => X i + Y i) := by
    intro i hi
    exact (Nat.add_lt_add (mask_implies ha hi) (mask_implies hb hi)).trans_eq
      (by unfold B; rw [pow_succ, mul_two])
  have he : vec B n (fun i => X i + Y i) = y := by
    rw [← add_vec]
    unfold X Y
    rw [recover bp (hlo.trans_lt hhi), recover bp ((Nat.sub_le _ _).trans_lt hhi),
      Nat.add_sub_of_le hlo]
  have hc := hsmall.get hj
  rw [he] at hc
  exact (Nat.le_add_right (X j) (Y j)).trans_eq hc.symm

private theorem guarded {w n x y : ℕ} (hw : 0 < w) (hlo : x ≤ y)
    (hhi : y < (2 ^ w) ^ n)
    (ha : x &&& (2 ^ (w - 1) * copies (2 ^ w) n) = 0)
    (hb : (y - x) &&& (2 ^ (w - 1) * copies (2 ^ w) n) = 0)
    {j : ℕ} (hj : j < n) :
    atDigit (2 ^ w) x j ≤ atDigit (2 ^ w) y j := by
  cases w with
  | zero => omega
  | succ w => exact compare (w := w) (n := n) hlo hhi ha hb hj

private theorem build_eq (f : ℕ → ℕ) (n : ℕ) :
    build f n = vec (2 ^ width) n (fun j => f (650 + j) % 2 ^ width) := by
  induction n with
  | zero => simp [build, vec]
  | succ n ih =>
    rw [build, ih, Nat.shiftLeft_eq, vec_tail, pow_mul, mul_comm (_ % _)]

private theorem slice_eq {j : ℕ} (z off : ℕ) (hj : j < 271) :
    atDigit (2 ^ width) (slice z off) j = digit z (off + j) := by
  have h (x : ℕ) :
      atDigit (2 ^ width) (x % (2 ^ width) ^ 271) j = atDigit (2 ^ width) x j := by
    rw [atDigit, atDigit, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
      ← pow_succ, Nat.mod_mod_of_dvd x (pow_dvd_pow _ hj)]
  rw [slice, pow_mul (2 : ℕ) width 271, h, atDigit, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, digit, Nat.shiftRight_eq_div_pow, Nat.mul_add, pow_add,
    pow_mul (2 : ℕ) width j]

private theorem fits_bound {z off y : ℕ} {f : ℕ → ℕ}
    (hc : fits z off f = true) (hl : 650 ≤ y) (hu : y ≤ 920) :
    digit z (off + (y - 650)) ≤ f y := by
  rw [fits, decide_eq_true_eq] at hc
  have h : Radix (2 ^ width) 271 (fun j => f (650 + j) % 2 ^ width) :=
    fun _ _ => Nat.mod_lt _ (by positivity)
  rw [build_eq, mask] at hc
  have hj : y - 650 < 271 := by omega
  have hx := guarded (w := width) (n := 271) (j := y - 650)
    (by decide) hc.1 h.lt hc.2.1 hc.2.2 hj
  rw [slice_eq z off hj, h.get hj, Nat.add_sub_of_le hl] at hx
  exact hx.trans (Nat.mod_le _ _)

private theorem test_bound {M z n pos y : ℕ} {f g : ℕ → ℕ}
    (hm : M ≤ 532) (hc : test z g n M pos f = true)
    (hl : 650 ≤ y) (hu : y ≤ 920) :
    corr z g n (offset M y + pos) ≤ f y := by
  rw [corr, show n + (offset M y + pos) =
    n + (offset M 650 + pos) + (y - 650) by unfold offset; omega]
  exact fits_bound hc hl hu

private theorem of_all {f : ℕ → Bool} {n lo : ℕ}
    (h : ∀ j, lo ≤ j → j < lo + n → f j = true) :
    checkRange f lo n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [checkRange, Bool.and_eq_true]
    exact ⟨ih fun j hj h' => h j hj (by omega), h _ (by omega) (by omega)⟩

variable {M i m : ℕ} {r : Record}

private theorem degree_ok (hm : M ≤ 532) (h : degree M i m r = true) :
    laneCheck M i r = true := by
  simp only [degree, Bool.and_eq_true] at h
  rw [laneCheck, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨h.1.1.1, ?_⟩, ?_⟩
  · have hp := h.1.1.2
    split_ifs at hp ⊢
    · rw [Bool.and_eq_true] at hp
      exact hp.1
    rfl
  refine of_all fun y hl hu => ?_
  have ht : y ≤ 920 := by omega
  have hq := test_bound hm h.1.2 hl ht
  have hs := checkRange_sound h.2 hl hu
  rw [price, decide_eq_true_eq] at hs
  rw [decide_eq_true_eq, upper]
  rcases hs with a | ⟨hi, a⟩
  · exact Or.inl ((Nat.mul_le_mul_left _ hq).trans a)
  have hp := h.1.1.2
  rw [ite_eq_left hi, Bool.and_eq_true] at hp
  have he := test_bound hm hp.2 hl ht
  refine Or.inr ⟨hi, ?_⟩
  rcases a with a | a
  · exact Or.inl ((Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _).trans a)
  exact Or.inr ((Nat.add_le_add_right (Nat.mul_le_mul_left _ he) _).trans a)

theorem valid_of_check {tags : ℕ → ℕ} (hm : M ≤ 532) (h : Valid M r tags) :
    valid M r := by
  have ht := h.2
  simp only [total, Bool.and_eq_true] at ht
  refine ⟨fun i hi => degree_ok hm (h.1 i hi), ?_⟩
  rw [endCheck, Bool.and_eq_true]
  refine ⟨ht.1.1.1, of_all fun y hl hu => ?_⟩
  have hy : y ≤ 920 := by omega
  have h₁ := test_bound hm ht.1.1.2 hl hy
  have h₂ := test_bound hm ht.1.2 hl hy
  rw [totalCheck, decide_eq_true_eq]
  exact ⟨h₁, h₂, of_decide_eq_true (checkRange_sound ht.2 hl hu)⟩

end CollatzLocal.Narrow.Suffix.Vector
end

/-!
# Checking the numerical module in isolation

The arithmetic rows can be verified without importing the analytic
library. The identities below transfer those exact checks to the
definitions used by the real inequalities.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Suffix

private theorem acc_transfer : Calc.acc = Orbit.acc := by
  funext f n
  induction n with
  | zero => rfl
  | succ n ih => rw [Calc.acc, Orbit.acc, ih]

private theorem range_transfer : Calc.checkRange = Five.Swap.checkRange := by
  funext f lo n
  induction n with
  | zero => rfl
  | succ n ih => rw [Calc.checkRange, Five.Swap.checkRange, ih]

private theorem difference_transfer : Calc.difference = Orbit.difference := by
  funext f n
  induction n with
  | zero => rfl
  | succ n ih => rw [Calc.difference, Orbit.difference, ih]

private theorem signed_transfer : Calc.signed = Orbit.signed := by
  funext M i
  induction i with
  | zero => rfl
  | succ i ih => rw [Calc.signed, Orbit.signed, difference_transfer, ih]

private theorem reverse_transfer : Calc.reverseRow = reverseRow := by
  funext f n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Calc.reverseRow, reverseRow, ih]
    rfl

private theorem build_transfer : Calc.Vector.build = Vector.build := by
  funext f n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Calc.Vector.build, Vector.build, ih]
    rfl

private theorem prices_transfer : Calc.prices = prices := by decide +kernel
private theorem squares_transfer : Calc.squares = squares := by decide +kernel

private theorem weight_transfer : Calc.weight = weight := by
  funext t
  rw [Calc.weight]
  split_ifs with h1 h2 h3 h4
  · subst t; decide +kernel
  · subst t; decide +kernel
  · subst t; decide +kernel
  · subst t; decide +kernel
  rw [prices_transfer]
  rfl

private theorem coeff_transfer : Calc.coeff = coeff := by
  funext M i j
  rw [Calc.coeff, coeff, signed_transfer]
  rfl

private theorem square_transfer : Calc.square = square := by
  funext M i j
  rw [Calc.square, square, coeff_transfer]

private theorem choose_transfer : Calc.choose = choose := by
  funext M j
  rw [Calc.choose, choose, signed_transfer]

private theorem outside_transfer : Calc.outside = outside := by
  funext M j
  simp only [Calc.outside, outside, choose_transfer]
  rfl

private theorem moment_transfer : Calc.moment = moment := by
  funext M j
  rw [Calc.moment, moment, choose_transfer, acc_transfer]
  rfl

private theorem safe_transfer : Calc.safe = safe := by
  funext f n
  rw [Calc.safe, safe, acc_transfer]
  rfl

private theorem anchor_transfer : Calc.anchor = anchor := by
  funext M i e y v
  simp only [Calc.anchor, anchor, coeff_transfer, weight_transfer]
  rfl

private theorem boolean_transfer {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem back_transfer : Calc.backCheck = backCheck := by
  funext M i e r z y
  apply boolean_transfer
  simp only [Calc.backCheck, backCheck, decide_eq_true_eq, anchor_transfer]
  rfl

private theorem front_transfer : Calc.frontCheck = frontCheck := by
  funext M i z y
  apply boolean_transfer
  simp only [Calc.frontCheck, frontCheck, decide_eq_true_eq, anchor_transfer]
  rfl

private theorem max_transfer : Calc.maxCheck = maxCheck := by
  funext M i p
  simp only [Calc.maxCheck, maxCheck, back_transfer, front_transfer, range_transfer]

private theorem width_transfer : Calc.width = width := rfl

private theorem copies_transfer : Calc.Vector.copies = Diagonal.copies := rfl

private theorem mask_transfer : Calc.Vector.mask = Vector.mask := by
  rw [Calc.Vector.mask, Vector.mask, copies_transfer, width_transfer]

private theorem slice_transfer : Calc.Vector.slice = Vector.slice := by
  funext z n
  rw [Calc.Vector.slice, Vector.slice, width_transfer]

private theorem fits_transfer : Calc.Vector.fits = Vector.fits := by
  funext z off f
  apply boolean_transfer
  simp only [Calc.Vector.fits, Vector.fits, decide_eq_true_eq, build_transfer,
    mask_transfer, slice_transfer]

private theorem test_transfer : Calc.Vector.test = Vector.test := by
  funext z g n M pos f
  rw [Calc.Vector.test, Vector.test, fits_transfer, reverse_transfer]
  rfl

def unpack (r : Calc.Record) : Record := ⟨r.tail, r.lane, r.peak⟩

private theorem degree_transfer (M i m : ℕ) (r : Calc.Record)
    (h : Calc.Vector.degree M i m r = true) :
    Vector.degree M i m (unpack r) = true := by
  simp only [Calc.Vector.degree, Bool.and_eq_true, decide_eq_true_eq, safe_transfer,
    square_transfer, max_transfer, test_transfer, prices_transfer, squares_transfer,
    coeff_transfer, range_transfer] at h
  simp only [Vector.degree, Bool.and_eq_true, decide_eq_true_eq]
  exact h

private theorem total_transfer (M : ℕ) (r : Calc.Record)
    (h : Calc.Vector.total M r = true) :
    Vector.total M (unpack r) = true := by
  simp only [Calc.Vector.total, Bool.and_eq_true, decide_eq_true_eq, safe_transfer,
    outside_transfer, moment_transfer, test_transfer, prices_transfer, range_transfer,
    acc_transfer] at h
  simp only [Vector.total, Bool.and_eq_true, decide_eq_true_eq]
  exact h

theorem unpack_check {M : ℕ} {r : Calc.Record} {tags : ℕ → ℕ} (hm : M ≤ 532)
    (h : Calc.Vector.Valid M r tags) : valid M (unpack r) :=
  Vector.valid_of_check (tags := tags) hm
    ⟨fun i hi => degree_transfer _ _ _ _ (h.1 i hi), total_transfer _ _ h.2⟩

end CollatzLocal.Narrow.Suffix
end
