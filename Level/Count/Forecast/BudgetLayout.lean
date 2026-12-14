module

public import Level.Count.Comparison.CompactMore
public import Level.Count.Forecast.BudgetWords
public import Level.Count.Forecast.BudgetRows
public import Level.Count.Forecast.BudgetInterval
public import Level.Count.Forecast.BudgetBlock

/-!
# Complete a partial adaptive row

The 5- and 6-mark masks suffice at early endings. At later endings the
7- through 13-mark masks must also satisfy smaller numerator bounds.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Adaptive

open CollatzPosDens.Level.FixedTime CollatzLocal.Fold
open Block (shifted_residue pad_word)

private theorem num_le (w : BWord) : numerator w ≤ 3 ^ ones w * 2 ^ w.length := by
  have h := Nat.le_mul_of_pos_left (numerator w + 2 ^ w.length)
    (by positivity : 0 < 2 ^ ones w)
  exact (Nat.le_add_right _ _).trans (h.trans (numerator_bound w))

theorem header_row {k x : ℕ} (hk : k ≤ 8) (hx : ¬3 ∣ x) :
    ∃ w : BWord, w.length ≤ 91 ∧ ones w = 13 - k ∧
      numerator w ≡ x [MOD 3 ^ 14] ∧ numerator w ≤ budget k := by
  by_cases h8 : k = 8
  · subst k
    obtain ⟨w, hw, ho, he⟩ := Compact.full91 x hx
    have hn := numerator_bound w
    rw [hw, ho] at hn
    refine ⟨w, hw.le, ho, he, ?_⟩
    change numerator w ≤ (3 ^ 5 - 2 ^ 5) * 2 ^ 86
    omega
  by_cases h7 : k = 7
  · subst k
    obtain ⟨w, hw, ho, he⟩ := Compact.full60 x hx
    have hn := numerator_bound w
    rw [hw, ho] at hn
    refine ⟨w, by omega, ho, he, ?_⟩
    change numerator w ≤ (3 ^ 6 - 2 ^ 6) * 2 ^ 54
    omega
  by_cases h6 : k = 6
  · subst k
    exact Compact.bounded7 x hx
  by_cases h5 : k = 5
  · subst k
    exact Compact.bounded8 x hx
  obtain ⟨w, hw, ho, hm, hn⟩ := Compact.bounded9to13 (r := 13 - k) (by omega) (by omega) x hx
  refine ⟨w, hw, ho, hm, ?_⟩
  simp only [budget, h8, h7, h6, ite_false]
  exact hn.trans (by decide)

private theorem low_le {t k : ℕ} {w : BWord} (hw : w.length = t)
    (ho : ones w = k) (hk : k ≤ 8) :
    low k w ≤ 2 ^ t * 3 ^ 14 := by
  have hx := num_le w
  rw [ho, hw] at hx
  apply (Nat.mul_le_mul_left (3 ^ (13 - k)) hx).trans
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), mul_comm]
  exact Nat.mul_le_mul_left _ (by decide)

theorem extension {z : ℕ} (hz : ¬3 ∣ z) (y : ℕ) :
    Extension z y := by
  intro t k w ht ha hw ho
  have h3 : 3 ∣ low k w + 3 ^ 13 * y := by
    unfold low
    have hk := ha.1
    exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
      (dvd_mul_of_dvd_left (by decide) _)
  obtain ⟨x, hx, he⟩ := shifted_residue hz h3 278 t
  obtain ⟨u, hu, hu', hm, hb⟩ := header_row ha.1 hx
  obtain ⟨v, hv, hv', hh⟩ := pad_word (u ++ w) 278 (by rw [List.length_append, hw]; omega)
  have hW : numerator v = low k w + 2 ^ t * numerator u := by
    unfold low
    rw [hh, Joined.append_value, hw, hu', add_comm]
  refine ⟨numerator v, numerator u, ⟨v, hv, ?_, rfl, ?_⟩, hW, ?_⟩
  · have hk := ha.1
    rw [hv', show ones (u ++ w) = ones u + ones w by simp [ones], hu', ho]
    exact Nat.sub_add_cancel (by omega)
  · rw [hW, add_comm (low k w), add_assoc]
    exact ((hm.mul_left _).add_right _).trans he
  rw [hW, add_comm (low k w)]
  have htot := size_bound ht ha
  rw [mul_add] at htot
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ hb) (low_le hw ho ha.1)).trans htot

end CollatzLocal.Narrow.Adaptive

/-!
# Adaptively writing 40 marks on seven rows

A state holds the low part of the open row and a packet of finished
rows. A closure has no binary cost. It only changes the additive offset
at the current bit and consumes a row. Otherwise the next binary place
either contributes zero or consumes one mark of odd weight.
-/

namespace CollatzLocal.Narrow.Adaptive

open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

variable {z y : ℕ}

def Target (z y : ℕ) (v : ℤ) : Prop :=
  ∃ H : ℕ, Packet z y 7 H ∧ H ≤ 969000 * scale ∧ (H : ℤ) = v

private def tail (z y t : ℕ) (P v : ℤ) : Prop := Target z y (P + 2 ^ t * v)

private def partialSum (H k : ℕ) (w : BWord) : ℤ := (H : ℤ) + low k w

private def emptyWord (t : ℕ) := List.replicate t false

private theorem empty_ones (t : ℕ) : ones (emptyWord t) = 0 := by
  exact (Block.zeros t).2

private theorem partial_none {w : BWord} (hw : ones w = 0) (H : ℕ) :
    partialSum H 0 w = H := by
  have hn := numerator_bound w
  rw [hw, pow_zero, pow_zero, one_mul, one_mul] at hn
  simp [partialSum, low, show numerator w = 0 by omega]

private theorem carry {t H k a d : ℕ} {w : BWord} {v : ℤ}
    (he : a = low k w + 2 ^ t * d)
    (h : tail z y t (partialSum (H + a) 0 (emptyWord t)) v) :
    tail z y t (partialSum H k w) (d + v) := by
  rw [partial_none (empty_ones t)] at h
  unfold tail at h ⊢
  unfold partialSum
  convert h using 1
  rw [he]
  push_cast
  ring

private theorem skip {t H k : ℕ} {w : BWord} {v : ℤ}
    (h : tail z y (t + 1) (partialSum H k (false :: w)) v) :
    tail z y t (partialSum H k w) (2 * v) := by
  unfold tail at h ⊢
  rw [pow_succ, mul_assoc] at h
  exact h

private theorem mark {t H k : ℕ} {w : BWord} {v : ℤ} (hw : w.length = t) (hk : k ≤ 8)
    (h : tail z y (t + 1) (partialSum H (k + 1) (true :: w)) v) :
    tail z y t (partialSum H k w) ((3 : ℤ) ^ (12 - k) + 2 * v) := by
  unfold tail at h ⊢
  convert h using 1
  simp only [partialSum, low, numerator, hw, show 13 - k = 12 - k + 1 by omega,
    show 13 - (k + 1) = 12 - k by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_succ]
  ring

/-- Complete the open row and use empty low words in any unused rows. -/
private theorem finish (he : Extension z y) {b s t k j H : ℕ} {w : BWord}
    (ht : t ≤ 155) (hs : s + k ≤ t) (ha : allowed t k)
    (hw : w.length = t) (ho : ones w = k) (hb : j + b = 7) (hk : b = 0 → k = 0)
    (hp : Packet z y j H) (hH : H ≤ (117000 * j + reserve s) * scale) :
    ∃ v, tail z y t (partialSum H k w) v := by
  induction b generalizing s k j H w with
  | zero =>
    rw [Nat.add_zero] at hb
    subst j
    have hk' := hk rfl
    rw [hk', partial_none (ho.trans hk')]
    exact ⟨0, H, hp, final_bound hH, by ring⟩
  | succ b ih =>
    obtain ⟨a, d, hrow, had, hmax⟩ := he ht ha hw ho
    have hl := reserve_step hs hH hmax
    obtain ⟨v, hv⟩ := ih (s := t) (k := 0) (w := emptyWord t)
      (by omega) (allowed_zero t) List.length_replicate (empty_ones t)
      (by omega) (fun _ => rfl) (hp.add hrow) hl
    exact ⟨_, carry had hv⟩

set_option maxHeartbeats 800000 in
-- Two decreasing quantities are handled by induction on their sum.
private theorem construct (he : Extension z y) (d : ℕ)
    {m b r s t k j H : ℕ} {w : BWord} (hd : m + b < d) (ht : t + m = 155)
    (hs : s + k ≤ t) (ha : allowed t k) (hw : w.length = t) (ho : ones w = k)
    (hb : j + b = 7) (hr : r + k + 2 ≤ 6 * b + penalty s)
    (hp : Packet z y j H) (hH : H ≤ (117000 * j + reserve s) * scale) :
    Rich m r (tail z y t (partialSum H k w)) := by
  induction d generalizing m b r s t k j H w with
  | zero => omega
  | succ d ih =>
    have hs' := penalty_two s
    by_cases hstop : m = 0 ∨ r = 0
    · exact .done hstop (finish he (by omega) hs ha hw ho hb (by omega) hp hH)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    by_cases hc : k < cap t
    · obtain ⟨hf, hm⟩ := allowed_next hc
      have hfree : ones (false :: w) = k := by simpa [ones] using ho
      have hmark : ones (true :: w) = k + 1 := by
        simp [ones] at ho ⊢
        omega
      have h0 := ih (m := m) (b := b) (r := r + 1) (s := s) (w := false :: w)
        (by omega) (by omega) (by omega) hf (by rw [List.length_cons, hw]) hfree hb hr hp hH
      have h1 := ih (m := m) (b := b) (r := r) (s := s) (w := true :: w)
        (by omega) (by omega) (by omega) hm (by rw [List.length_cons, hw]) hmark hb (by omega) hp hH
      exact .step (c := (3 : ℤ) ^ (12 - k)) (Odd.pow (by decide : Odd (3 : ℤ))) h0 h1
        (fun _ h => skip h) (fun _ h => mark hw ha.1 h)
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
      obtain ⟨a, u, hrow, hau, hmax⟩ := he (by omega) ha hw ho
      have hb' := enough (by omega) hs (le_of_not_gt hc)
      have hl := reserve_step hs hH hmax
      have hn := ih (m := m + 1) (b := b) (r := r + 1) (s := t) (k := 0)
        (w := emptyWord t) (by omega) ht (by omega) (allowed_zero t) List.length_replicate
        (empty_ones t) (by omega) (by omega) (hp.add hrow) hl
      exact .shift u hn (fun _ h => carry hau h)

theorem rich (he : Extension z y) : Rich 155 40 (Target z y) := by
  have h := construct he 163 (m := 155) (b := 7) (r := 40) (s := 0) (t := 0)
    (k := 0) (j := 0) (H := 0) (w := emptyWord 0)
    (by decide) rfl le_rfl (allowed_zero 0) List.length_replicate (empty_ones 0)
    rfl (by decide) .nil (Nat.zero_le _)
  rw [partial_none (empty_ones 0)] at h
  exact .shift 0 h (by
    intro v hv
    simpa only [tail, Nat.cast_zero, pow_zero, one_mul, zero_add] using hv)

theorem baseline (he : Extension z y) :
    ∃ H, Packet z y 7 H ∧ (H : ℤ) ≡ 0 [ZMOD (2 : ℤ) ^ 155] := by
  obtain ⟨v, hv⟩ := finish he (b := 7) (s := 0) (t := 155)
    (k := 0) (j := 0) (H := 0) (w := emptyWord 155) le_rfl (by decide)
    (allowed_zero 155) List.length_replicate (empty_ones 155) rfl (fun _ => rfl)
    .nil (Nat.zero_le _)
  rw [partial_none (empty_ones 155)] at hv
  obtain ⟨H, hp, _, hH⟩ := hv
  refine ⟨H, hp, Int.modEq_iff_dvd.mpr ⟨-v, ?_⟩⟩
  rw [hH]
  ring

end CollatzLocal.Narrow.Adaptive

/-!
# Three rows for the carry

Fix a common header for each of the three residues. The remaining
eight marks describe the quotient after removing 3^9. Varying the
three dictionary entries supplies every required integral carry.
-/

namespace CollatzLocal.Narrow.Block

open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

private theorem correction_row (h₅ : Header.Full 91 5 14) {z : ℕ}
    (hz : ¬3 ∣ z) (y C : ℕ) :
    ∃ b : ℤ, ∀ {x : ℕ}, Dictionary.Entry C x → Shift 278 z y (b - 2 ^ 155 * x) := by
  let a := 3 ^ 5 * 2 ^ 155 * C + 3 ^ 13 * y
  have ha : 3 ∣ a := dvd_add (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide) _) _) (dvd_mul_of_dvd_left (by decide) _)
  obtain ⟨r, hr, he⟩ := shifted_residue hz ha 278 187
  obtain ⟨u, hu, hu', hum⟩ := h₅ r hr
  have hmod : 2 ^ 187 * numerator u + (3 ^ 5 * 2 ^ 155 * C + 3 ^ 13 * y) ≡
      2 ^ 278 * z [MOD 3 ^ 14] := ((hum.mul_left _).add_right _).trans he
  have hm : (2 : ℤ) ^ 187 * numerator u + (3 ^ 5 * 2 ^ 155 * C + 3 ^ 13 * y) ≡
      2 ^ 278 * z [ZMOD (3 : ℤ) ^ 14] := by exact_mod_cast hmod
  obtain ⟨b, hb⟩ := hm.dvd
  refine ⟨b, ?_⟩
  intro x hx
  obtain ⟨v, hv, hv', hvn⟩ := hx
  let a₀ := List.replicate 155 false
  have h0 : numerator a₀ = 0 ∧ ones a₀ = 0 := zeros _
  have hlen : a₀.length = 155 := List.length_replicate
  have hl : (v ++ a₀).length = 187 := by rw [List.length_append, hv, hlen]
  refine ⟨u ++ (v ++ a₀), by rw [List.length_append, hu, hl], ?_, ?_⟩
  · rw [show ones (u ++ (v ++ a₀)) = ones u + (ones v + ones a₀) by simp [ones],
      hu', hv', h0.2]
  rw [Joined.append_value, hl, hu', Joined.append_value, hlen,
    h0.1, mul_zero, add_zero, hvn]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_sub, ← hb]
  ring

theorem corrections (h₅ : Header.Full 91 5 14) {z : ℕ}
    (hz : ¬3 ∣ z) (y : ℕ) :
    ∃ b : ℤ, ∀ i : ℕ, i < 1048576 → ∃ u v w : ℤ,
      Shift 278 z y u ∧ Shift 278 z y v ∧ Shift 278 z y w ∧
        u + v + w = b - 2 ^ 155 * i := by
  obtain ⟨p, hp⟩ := correction_row h₅ hz y 14156
  obtain ⟨q, hq⟩ := correction_row h₅ hz y 8675
  obtain ⟨r, hr⟩ := correction_row h₅ hz y 15236
  refine ⟨p + q + r - 2 ^ 155 * 54997, ?_⟩
  intro i hi
  obtain ⟨a, c, d, ha, hc, hd, he⟩ := Dictionary.interval hi
  refine ⟨_, _, _, hp ha, hq hc, hr hd, ?_⟩
  have hs : (a : ℤ) + c + d = 54997 + i := by exact_mod_cast he
  linear_combination -2 ^ 155 * hs

end CollatzLocal.Narrow.Block

/-!
# The 155-bit preliminary layout

Compare a seven-row packet to a fixed baseline packet. A common
shift by the integer part of the baseline numerator puts all the
signed carries in the one interval supplied by the three extra rows.
-/

namespace CollatzLocal.Narrow.Adaptive

open Finset CollatzLocal.Fold
open Block (Coord Shift translations)
open scoped Pointwise

variable {z y : ℕ}

private theorem Row.shift {H : ℕ} (h : Row z y H) :
    ∃ a : ℤ, Shift 278 z y a ∧ (H : ℤ) + 3 ^ 14 * a =
      2 ^ 278 * z - 3 ^ 13 * y := by
  obtain ⟨w, hw, ho, rfl, hm⟩ := h
  have hd : (numerator w : ℤ) + 3 ^ 13 * y ≡
      2 ^ 278 * z [ZMOD (3 : ℤ) ^ 14] := by exact_mod_cast hm
  obtain ⟨a, ha⟩ := hd.dvd
  refine ⟨a, ⟨w, hw, ho, ?_⟩, ?_⟩ <;> rw [← ha] <;> abel

private theorem Packet.sum {j H : ℕ} (h : Packet z y j H) (n : ℕ) :
    ∃ a : ℤ, (a : Coord n) ∈ j • translations n 278 z y ∧
      (H : ℤ) + 3 ^ 14 * a = j * (2 ^ 278 * (z : ℤ) - 3 ^ 13 * y) := by
  induction h with
  | nil =>
    refine ⟨0, ?_, by simp⟩
    rw [Int.cast_zero, zero_nsmul]
    exact zero_mem_zero
  | @add j H a _ ha ih =>
    obtain ⟨p, hp, he⟩ := ih
    obtain ⟨q, hq, hf⟩ := ha.shift
    refine ⟨p + q, ?_, ?_⟩
    · rw [Int.cast_add, succ_nsmul]
      exact add_mem_add hp (hq.mem n)
    rw [Nat.cast_add, Nat.cast_succ, add_mul, one_mul, ← he, ← hf, mul_add]
    abel

private def floorBase (H : ℕ) : ℤ := (H : ℤ) / (3 ^ 14 * 2 ^ 155) - 969001

set_option maxHeartbeats 1000000 in
-- The exact quotient bound uses a 178-bit denominator.
private theorem carry_bound {H H₀ : ℕ} {a a₀ i j c : ℤ}
    (hh : H ≤ 969000 * scale)
    (he : (H : ℤ) + 3 ^ 14 * a = H₀ + 3 ^ 14 * a₀)
    (hc : a - a₀ - (j - i) = 2 ^ 155 * c)
    (hi : 0 ≤ i) (hi' : i < 2 ^ 155) (hj : 0 ≤ j) (hj' : j < 2 ^ 155) :
    ∃ u : ℕ, u < 1048576 ∧ a - 2 ^ 155 * u = a₀ + 2 ^ 155 * floorBase H₀ + j - i := by
  unfold scale at hh
  have hp : floorBase H₀ ≤ c ∧ c < floorBase H₀ + 1048576 := by
    unfold floorBase
    omega
  exact ⟨(c - floorBase H₀).toNat, by omega, by omega⟩

private theorem limit {H H₀ : ℕ} {a a₀ i j : ℤ}
    (hh : H ≤ 969000 * scale)
    (he : (H : ℤ) + 3 ^ 14 * a = H₀ + 3 ^ 14 * a₀)
    (hm : (H : ℤ) ≡ -(3 : ℤ) ^ 14 * (j - i) [ZMOD (2 : ℤ) ^ 155])
    (hm₀ : (H₀ : ℤ) ≡ 0 [ZMOD (2 : ℤ) ^ 155])
    (hi : 0 ≤ i) (hi' : i < 2 ^ 155) (hj : 0 ≤ j) (hj' : j < 2 ^ 155) :
    ∃ u : ℕ, u < 1048576 ∧ a - 2 ^ 155 * u = a₀ + 2 ^ 155 * floorBase H₀ + j - i := by
  have hl : (3 : ℤ) ^ 14 * (a - a₀) = H₀ - (H : ℤ) := by omega
  have hmod : (3 : ℤ) ^ 14 * (a - a₀) ≡ 3 ^ 14 * (j - i) [ZMOD (2 : ℤ) ^ 155] := by
    rw [hl]
    simpa only [zero_sub, neg_mul, neg_neg] using hm₀.sub hm
  have hd := hmod.symm.dvd
  rw [← mul_sub] at hd
  have hcop : IsCoprime ((2 : ℤ) ^ 155) (3 ^ 14) := by
    apply IsCoprime.pow_left
    apply IsCoprime.pow_right
    exact ⟨-1, 1, by norm_num⟩
  obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_left hd
  exact carry_bound hh he hc hi hi' hj hj'

private theorem corrections_mem (h₅ : Header.Full 91 5 14)
    (hz : ¬3 ∣ z) (y n : ℕ) :
    ∃ b : ℤ, ∀ i : ℕ, i < 1048576 →
      ((b - 2 ^ 155 * i : ℤ) : Coord n) ∈ (3 : ℕ) • translations n 278 z y := by
  obtain ⟨b, hb⟩ := Block.corrections h₅ hz y
  refine ⟨b, ?_⟩
  intro i hi
  obtain ⟨u, v, w, hu, hv, hw, he⟩ := hb i hi
  rw [← he, Int.cast_add, Int.cast_add]
  change (u : Coord n) + v + w ∈ ((1 : ℕ) + 1 + 1) • translations n 278 z y
  rw [succ_nsmul, succ_nsmul, one_nsmul]
  exact add_mem_add (add_mem_add (hu.mem n) (hv.mem n)) (hw.mem n)

theorem layout {z : ℕ} (hz : ¬3 ∣ z) (y n : ℕ) :
    LongLayout (translations n 278 z y) 1 := by
  have hs : Extension z y := @extension z hz y
  have hr := rich hs
  have hb : Odd (-(3 : ℤ) ^ 14) := by decide +kernel
  obtain ⟨H₀, hp₀, hm₀⟩ := baseline hs
  obtain ⟨a₀, _, he₀⟩ := hp₀.sum n
  obtain ⟨b, hcorr⟩ := corrections_mem Compact.full91 hz y n
  refine ⟨_, ((a₀ + 2 ^ 155 * floorBase H₀ + b : ℤ) : Coord n),
    hr.neighbor hb, hr.cover hb, ?_⟩
  intro i j hij
  obtain ⟨_, ⟨H, hp, hh, rfl⟩, hm⟩ := hij
  obtain ⟨a, ha, he⟩ := hp.sum n
  obtain ⟨u, hu, hu'⟩ := limit hh (he.trans he₀.symm) hm hm₀
    (Int.natCast_nonneg _) (by exact_mod_cast i.isLt)
    (Int.natCast_nonneg _) (by exact_mod_cast j.isLt)
  have hcomb : a + (b - 2 ^ 155 * u) = a₀ + 2 ^ 155 * floorBase H₀ + b + j.val - i.val := by
    linear_combination hu'
  rw [show (10 : ℕ) = 7 + 3 by rfl, add_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
  have ht := add_mem_add ha (hcorr u hu)
  rw [← Int.cast_add, hcomb, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast] at ht
  exact ht

end CollatzLocal.Narrow.Adaptive

namespace CollatzLocal.Narrow

theorem longLayout {z : ℕ} (hz : ¬3 ∣ z) (y n : ℕ) :
    LongLayout (Block.translations n 278 z y) 1 :=
  Adaptive.layout hz y n

end CollatzLocal.Narrow
end
