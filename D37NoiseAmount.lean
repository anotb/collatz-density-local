module
public import D37NoisePack
public import D37NoiseFlow

/-! The linear part of a price is one central coefficient. All bit words
are retained in this count. Each admissible starting count is scored once. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime Calendar.Digits
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6500

def seed (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => seed lo n + Fluctuation.code (lo+n) * base^(lo+n)
def startCode (d : Datum) := seed d.lo (d.hi+1-d.lo)
def amount (d : Datum) (s z : ℕ) : ℕ :=
  read base 1391 (expand z * ((base+1)^s * startCode d))

theorem seed_sum (lo n : ℕ) :
    seed lo n = ∑ k ∈ range n, Fluctuation.code (lo+k) * base^(lo+k) := by
  induction n with
  | zero => simp [seed]
  | succ n ih => rw [seed,ih,sum_range_succ]

theorem start_sum (d : Datum) :
    startCode d = ∑ k ∈ Icc d.lo d.hi, Fluctuation.code k * base^k := by
  rw [startCode,seed_sum]
  exact Finset.sum_bij' (fun i _ => d.lo+i) (fun i _ => i-d.lo)
    (fun i hi => by rw [mem_range] at hi; rw [mem_Icc]; omega)
    (fun i hi => by rw [mem_Icc] at hi; rw [mem_range]; omega)
    (fun i _ => by omega) (fun i hi => by rw [mem_Icc] at hi; omega)
    (fun _ _ => rfl)

def triples (d : Datum) (s : ℕ) := range 1392 ×ˢ (allWords s ×ˢ Icc d.lo d.hi)
def coeff (z : ℕ) (x : ℕ × BWord × ℕ) := weight z x.1 * Fluctuation.code x.2.2
def marker (x : ℕ × BWord × ℕ) := 1391-x.1 + (ones x.2.1 + x.2.2)

theorem no_carry {d : Datum} {s : ℕ} (hd : validCell d) (hs : s ≤ 2000) (z : ℕ) :
    (∑ x ∈ triples d s, coeff z x) < base := by
  have hc (x : ℕ × BWord × ℕ) (hx : x ∈ triples d s) : coeff z x ≤ lane*10^6 :=
    Nat.mul_le_mul (weight_lt _ _).le
      (cell_code hd (mem_product.mp (mem_product.mp hx).2).2).2
  refine lt_of_le_of_lt (sum_le_sum hc) ?_
  rw [sum_const,smul_eq_mul,triples,card_product,card_product,card_range,card_allWords,Nat.card_Icc]
  have hu := hd.2.2.2
  have hk : d.hi + 1 - d.lo ≤ 315 := by omega
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hs) hk))) ?_
  decide +kernel

theorem multiply (d : Datum) (s z : ℕ) :
    expand z * ((base+1)^s * startCode d) =
      ∑ x ∈ triples d s, coeff z x * base^(marker x) := by
  rw [reverse_eq,← Calendar.Digits.bits,start_sum,triples,sum_product,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product,sum_mul,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  dsimp only [marker,coeff]
  rw [pow_add,pow_add]
  ring

theorem amount_eq {d : Datum} {s : ℕ} (hd : validCell d) (hs : s ≤ 2000) (z : ℕ) :
    amount d s z = ∑ i ∈ range 1392, weight z i * income d s i := by
  rw [amount,multiply,read_weighted (by decide +kernel : 1 ≤ base) (no_carry hd hs z)
    marker 1391,sum_filter,triples,sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_product,income,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mem_range] at hi
  change (if 1391-i+(ones v+k)=1391 then weight z i * Fluctuation.code k else 0) =
    weight z i * (if ones v+k=i then Fluctuation.code k else 0)
  by_cases h : ones v+k=i
  · rw [ite_eq_left (by omega : 1391-i+(ones v+k)=1391),ite_eq_left h]
  rw [ite_eq_right (by omega : ¬1391-i+(ones v+k)=1391),ite_eq_right h,mul_zero]

#print axioms start_sum
#print axioms no_carry
#print axioms multiply
#print axioms amount_eq
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
