module
public import D37NoiseHistogram

/-! One integer product handles the unconstrained increments of either
head, at any extension time. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime Calendar.Digits
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768
set_option exponentiation.threshold 6000

theorem convolve {A : Finset ℕ} {g : ℕ → ℕ} {b h P : ℕ}
    (hp : P = ∑ i ∈ A, g i*b^i) (hb : 1 < b)
    (hc : 2^h * (∑ i ∈ A, g i) < b) (k : ℕ) :
    read b k ((b+1)^h * P) =
    ∑ v ∈ allWords h, ∑ i ∈ A, if ones v+i=k then g i else 0 := by
  have hl : (∑ x ∈ allWords h ×ˢ A, g x.2) < b := by
    rw [sum_product]
    change (∑ _ ∈ allWords h, ∑ i ∈ A, g i) < b
    rw [sum_const,card_allWords,nsmul_eq_mul]
    exact hc
  have he : (b+1)^h*P = ∑ x ∈ allWords h ×ˢ A, g x.2*b^(ones x.1+x.2) := by
    rw [hp,← Calendar.Digits.bits,sum_product,sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,pow_add]
  rw [he,read_weighted hb.le hl (fun x => ones x.1+x.2),sum_filter,sum_product]

def radix : ℕ := 2^512

def book : ℕ → ℕ
  | 0 => 0
  | n+1 => book n + slots n * radix^n

def ink := book 39 + 41*radix^39*geo radix 276
def register (k : ℕ) := 41*2^473 + read radix k ((radix+1)^485*ink)

theorem small (j : ℕ) : slots j ≤ 41 := by
  have hh : ∀ j < 39, slots j ≤ 41 := by decide +kernel
  rcases lt_or_ge j 39 with h|h
  · exact hh j h
  rw [slots,ite_eq_left h]

theorem book_eq (n : ℕ) : book n = ∑ j ∈ range n, slots j*radix^j := by
  induction n with
  | zero => simp [book]
  | succ n ih => rw [book,ih,sum_range_succ]

theorem ink_eq : ink = ∑ j ∈ range 315, slots j*radix^j := by
  rw [ink,book_eq,show (315:ℕ) = 39+276 by decide,sum_range_add,
    geo_eq (by decide +kernel : 1 < radix),mul_sum]
  refine congrArg ((∑ j ∈ range 39, slots j * radix^j) + ·) ?_
  refine sum_congr rfl fun j _ => ?_
  rw [slots,ite_eq_left (Nat.le_add_right 39 j),pow_add,mul_assoc]

theorem register_eq {k : ℕ} (hk : k < 315) : register k = price k := by
  have h : 2^485 * (∑ i ∈ range 315, slots i) < radix := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (sum_le_sum fun i _ => small i)) ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    decide +kernel
  rw [register,convolve ink_eq (by decide +kernel) h k,price]
  refine congrArg (41*2^473 + ·) ?_
  refine sum_congr rfl fun v _ => ?_
  by_cases he : ones v ≤ k
  · rw [sum_eq_single_of_mem (k-ones v) (mem_range.mpr (by omega : k-ones v < 315)),
      ite_eq_left (Nat.add_sub_of_le he),digits,ite_eq_left he]
    intro j _ hj
    exact ite_eq_right (by omega : ¬ ones v+j = k)
  rw [digits,ite_eq_right he]
  exact sum_eq_zero fun j _ => ite_eq_right (by omega : ¬ ones v+j = k)

#print axioms convolve
#print axioms ink_eq
#print axioms register_eq
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
