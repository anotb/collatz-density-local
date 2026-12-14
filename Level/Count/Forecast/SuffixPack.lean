module

public import Level.Count.Power.PowerJets

/-!
# Recovering shifted dot products from a packed multiplication

The multiplier is formed in decreasing order of powers. For each output
position the unaligned lower digits have total contribution bounded by
the sum of the coefficients. This proves a one-sided estimate without
any conditions on digits outside the slice being read.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Suffix
open Finset Orbit

def width : ℕ := 1344

def digit (z i : ℕ) : ℕ := (z >>> (width * i)) % 2 ^ width

def reverseRow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => (reverseRow f n <<< width) + f (n + 1)

def corr (z : ℕ) (f : ℕ → ℕ) (n x : ℕ) : ℕ :=
  digit (reverseRow f n * z) (n + x)

private theorem reverse_eq (f : ℕ → ℕ) (n : ℕ) :
    reverseRow f n = ∑ i ∈ range (n + 1), f i * (2 ^ width) ^ (n - i) := by
  induction n with
  | zero => simp [reverseRow]
  | succ n ih =>
    rw [reverseRow, Nat.shiftLeft_eq, ih, sum_mul, sum_range_succ _ (n + 1),
      Nat.sub_self, pow_zero, mul_one]
    refine congrArg (· + f (n + 1)) (sum_congr rfl fun i hi => ?_)
    rw [mem_range] at hi
    rw [show n + 1 - i=n - i + 1 by omega, pow_succ, mul_assoc]

private theorem digit_eq (z i : ℕ) :
    digit z i = z / (2 ^ width) ^ i % 2 ^ width := by
  rw [digit, Nat.shiftRight_eq_div_pow, pow_mul]

private theorem product_bounds (f : ℕ → ℕ) (z n x : ℕ) :
    let U := 2 ^ width
    let A := reverseRow f n * z / U ^ (n + x)
    let Y := ∑ i ∈ range (n + 1), f i * (z / U ^ (x + i))
    Y ≤ A ∧ A ≤ Y + acc f (n + 1) := by
  dsimp only
  let U := 2 ^ width
  have hp : 0 < U := by unfold U; positivity
  have hr : 0 < U ^ (n + x) := by positivity
  have he (i : ℕ) (hi : i ∈ range (n + 1)) :
      U ^ (n + x) = U ^ (n - i) * U ^ (x + i) := by
    rw [mem_range] at hi
    rw [← pow_add, show n - i + (x + i)=n + x by omega]
  constructor
  · rw [Nat.le_div_iff_mul_le hr, reverse_eq, sum_mul, sum_mul]
    refine sum_le_sum fun i hi => ?_
    change f i * (z / U ^ (x + i)) * U ^ (n + x) ≤ f i * U ^ (n - i) * z
    rw [he i hi, mul_mul_mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self z _)
  · apply le_of_mul_le_mul_right _ hr
    refine (Nat.div_mul_le_self _ _).trans ?_
    rw [reverse_eq, acc_eq, ← sum_add_distrib, sum_mul, sum_mul]
    refine sum_le_sum fun i hi => ?_
    change f i * U ^ (n - i) * z ≤ (f i * (z / U ^ (x + i)) + f i) * U ^ (n + x)
    rw [he i hi, ← Nat.mul_succ, mul_mul_mul_comm]
    apply Nat.mul_le_mul_left
    exact (Nat.lt_mul_div_succ z (by positivity : 0 < U ^ (x + i))).le.trans_eq (by simp only [Nat.succ_eq_add_one]; ring)

theorem corr_bound {z n x H : ℕ} {f : ℕ → ℕ}
    (hw : ∀ i ≤ n, digit z (x + i) < H)
    (hf : acc f (n + 1) * H < 2 ^ width) :
    (∑ i ∈ range (n + 1), f i * digit z (x + i)) ≤ corr z f n x := by
  let U := 2 ^ width
  let Y := ∑ i ∈ range (n + 1), f i * digit z (x + i)
  let K := ∑ i ∈ range (n + 1), f i * (z / U ^ (x + i) / U)
  have hc : Y + U * K = ∑ i ∈ range (n + 1), f i * (z / U ^ (x + i)) := by
    unfold Y K
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm U, ← mul_add, digit_eq]
    exact congrArg (f i * ·) (Nat.mod_add_div _ _)
  have hz : Y + acc f (n + 1) < U := by
    refine lt_of_le_of_lt ?_ hf
    unfold Y
    rw [acc_eq, ← sum_add_distrib, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (hw i (mem_range_succ_iff.mp hi))
  obtain ⟨hl, hu⟩ := product_bounds f z n x
  change Y ≤ digit (reverseRow f n * z) (n + x)
  rw [digit_eq]
  rw [← hc] at hl hu
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hl
  rw [he, add_right_comm Y, Nat.add_mul_mod_self_left]
  rw [he] at hu
  rw [Nat.mod_eq_of_lt (show Y + e<U by omega)]
  exact Nat.le_add_right _ _

end CollatzLocal.Narrow.Suffix
end
