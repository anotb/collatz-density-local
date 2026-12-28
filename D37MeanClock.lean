module
public import D37MeanNum
public import D37SeedCap

/-! A sliding window of length ninety gives every needed clock entry at once. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Settle
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open Calendar.Digits
set_option exponentiation.threshold 6000
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def base := Price.B
theorem ok : 1 < base := Price.base
def high (c : Fin 8) := (Calendar.first c).high
def series (c : Fin 8) := (base+1)^(rest 616 c) * geo base 90
def stripe (c : Fin 8) := series c / base^(high c-314) % base^127
def piece (c : Fin 8) (i : ℕ) := stripe c / base^(314-i) % base
def total (i : ℕ) := ∑ c : Fin 8, piece c i * 2^(2147-rest 616 c)
theorem prices : ∀ a < 127, score (188+a) * 2^2150 ≤ total (188+a) * 2^48 := by
  decide +kernel

theorem read_eq (k P : ℕ) : read base k P = P/base^k%base := by
  have hh := Nat.mod_add_div (P%base^(k+1)) (base^k)
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow base (Nat.le_succ k))] at hh
  have hs : P%base^(k+1)-P%base^k = base^k*(P%base^(k+1)/base^k) := by omega
  rw [Calendar.Digits.read,band,hs,Nat.mul_div_cancel_left _ (pow_pos (by exact ok.le) k),
    pow_succ,Nat.mod_mul_right_div_self]

theorem limits : ∀ c, high c = (Calendar.first c).low+89 ∧ 314 ≤ high c := by
  decide +kernel

theorem piece_eq (c : Fin 8) {i : ℕ} (hl : 188 ≤ i) (hr : i ≤ 314) :
    piece c i = read base (high c - i) (series c) := by
  have h : 127 = (314-i)+(i-187) := by omega
  have he : high c - i = high c - 314 + (314-i) := by have := (limits c).2; omega
  rw [piece,stripe,h,pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _
    (dvd_pow_self base (show i-187 ≠ 0 by omega)),Nat.div_div_eq_div_mul,
    ← pow_add, ← he,read_eq]

theorem slot_eq (c : Fin 8) {i : ℕ} (hl : 188 ≤ i) (hr : i ≤ 314) :
    (piece c i:ℝ)/2^(rest 616 c) = slot 616 c i := by
  let A := allWords (rest 616 c) ×ˢ range 90
  let d (x : BWord × ℕ) := ones x.1+x.2
  have hb : (∑ _x ∈ A, (1:ℕ)) < base := by
    rw [sum_const,smul_eq_mul,mul_one]
    unfold A
    rw [card_product,card_allWords,card_range]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0<2) (Price.dates c).2)) (by decide +kernel)
  have he : series c = ∑ x ∈ A, 1 * base^(d x) := by
    unfold A series d
    rw [geo_eq ok, ← Calendar.Digits.bits, sum_product,sum_mul]
    simp only [pow_add,mul_sum,one_mul]
  rw [piece_eq c hl hr,he,read_weighted ok.le hb d, sum_filter]
  unfold A d slot chance nativeAvg
  rw [sum_product,Nat.cast_sum]
  refine congrArg (fun y : ℝ => y/2^(rest 616 c)) (sum_congr rfl fun v _ => ?_)
  have hv := (limits c).1
  have hv' := (limits c).2
  change (↑(∑ k ∈ range 90, if ones v+k = high c-i then (1:ℕ) else 0):ℝ) =
    if (Calendar.first c).low ≤ i+ones v ∧ i+ones v ≤ high c then 1 else 0
  split
  · rw [sum_eq_single_of_mem (high c-i-ones v) (mem_range.mpr (by omega)),
      ite_eq_left (by omega : ones v + (high c-i-ones v) = high c-i), Nat.cast_one]
    intro k _ hk
    exact ite_eq_right (by omega)
  rw [sum_eq_zero,Nat.cast_zero]
  intro k hk
  rw [mem_range] at hk
  exact ite_eq_right (by omega)

theorem clock_price {i : ℕ} (hl : 188 ≤ i) (hr : i ≤ 314) :
    (score i:ℝ)/2^48 ≤ clock 616 i := by
  have h := prices (i-188) (by omega)
  rw [Nat.add_sub_of_le hl] at h
  refine le_trans (b:=(total i:ℝ)/2^2150) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h
  rw [total,Nat.cast_sum,clock,sum_div,sum_div]
  refine sum_le_sum fun c _ => ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← slot_eq c hl hr]
  have e : (2:ℝ)^2150 = 2^(2147-rest 616 c) * (2^(rest 616 c)*8) := by
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (Price.dates c).2]
    norm_num
  rw [e]
  exact le_of_eq (by field_simp)

#print axioms prices
#print axioms clock_price
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Settle
end
