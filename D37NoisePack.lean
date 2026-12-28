module
public import D37VisitDigits

/-! A balanced conversion of fixed-width fields into polynomial coefficients. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset Calendar.Digits
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8000

def field (w z i : ℕ) := z/(2^w)^i % 2^w

def polynomial (w b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, z => if n=0 then 0 else z%2^w
  | k+1, n, z =>
    if n ≤ 1 then if n=0 then 0 else z%2^w
    else
      let h := n/2
      polynomial w b k h (z &&& (2^(w*h)-1)) +
        (polynomial w b k (n-h) (z >>> (w*h)) <<< (b*h))

theorem field_low {w z i h : ℕ} (hi : i < h) :
    field w (z &&& (2^(w*h)-1)) i = field w z i := by
  obtain ⟨j,hj⟩ : ∃ j, h = i+(j+1) := ⟨h-i-1,by omega⟩
  rw [field,Nat.and_two_pow_sub_one_eq_mod,pow_mul,hj,pow_add,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self _ (Nat.succ_ne_zero j))]
  rfl

theorem field_high (w z i h : ℕ) : field w (z >>> (w*h)) i = field w z (h+i) := by
  rw [field,Nat.shiftRight_eq_div_pow,pow_mul,Nat.div_div_eq_div_mul,← pow_add]
  rfl

theorem polynomial_eq (w b k n z : ℕ) (hn : n ≤ 2^k) :
    polynomial w b k n z = ∑ i ∈ range n, field w z i * (2^b)^i := by
  induction k generalizing n z with
  | zero =>
    rw [pow_zero] at hn
    have ht : n=0 ∨ n=1 := by omega
    rcases ht with h|h <;> simp [h,polynomial,field]
  | succ k ih =>
    rw [polynomial]
    split
    next h =>
      have ht : n=0 ∨ n=1 := by omega
      rcases ht with h|h <;> simp [h,field]
    rw [pow_succ] at hn
    let h := n/2
    have hh : h ≤ n := by unfold h;omega
    have h1 : h ≤ 2^k := by unfold h;omega
    have h2 : n-h ≤ 2^k := by unfold h;omega
    dsimp only
    rw [ih _ _ h1,ih _ _ h2,Nat.shiftLeft_eq,pow_mul 2 b h,sum_mul]
    conv_rhs => rw [← Nat.add_sub_of_le hh,sum_range_add]
    refine congrArg₂ (·+·) ?_ ?_
    · exact sum_congr rfl fun i hi => by rw [field_low (mem_range.mp hi)]
    refine sum_congr rfl fun i _ => ?_
    rw [field_high,pow_add,mul_assoc,mul_comm ((2^b)^i)]

def lane : ℕ := 2^160
def base : ℕ := 2^2304
def expand (z : ℕ) := polynomial 160 2304 11 1392 z
def total (z : ℕ) := polynomial 160 0 11 1392 z
def weight (z i : ℕ) := field 160 z (1391-i)

theorem weight_lt (z i : ℕ) : weight z i < lane := Nat.mod_lt _ (by positivity)
theorem expand_eq (z : ℕ) : expand z = ∑ i ∈ range 1392, field 160 z i * base^i :=
  polynomial_eq 160 2304 11 1392 z (by decide)
theorem total_eq (z : ℕ) : total z = ∑ i ∈ range 1392, field 160 z i := by
  simp only [total,polynomial_eq 160 0 11 1392 z (by decide),pow_zero,one_pow,mul_one]

theorem reverse_eq (z : ℕ) :
    expand z = ∑ i ∈ range 1392, weight z i * base^(1391-i) := by
  rw [expand_eq,← sum_range_reflect]
  exact sum_congr rfl fun i hi => by
    rw [show (1392:ℕ)-1-i = 1391-i by omega]
    rfl

#print axioms field_low
#print axioms polynomial_eq
#print axioms expand_eq
#print axioms total_eq
#print axioms reverse_eq
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
