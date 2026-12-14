module

public import Level.Count.Comparison.ErrorExcess
public import Level.Five.CrestCountCentral

/-!
# A binomial excess estimate from the central coefficient

Use the ratio of successive coefficients only from the boundary to
the centre of the row. A linear potential controls the sum beyond the
boundary, including its positive-part weight.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ForecastTail

open Finset

variable {n h x : ℕ}

def gap (n h : ℕ) := n - 2 * h + 1

def mass (n h : ℕ) := ∑ i ∈ range (n + 1), n.choose i * (h - i)

private theorem potential (hh : 2 * h ≤ n) (k : ℕ) (hk : k ≤ h) :
    gap n h ^ 2 * (∑ i ∈ range k, n.choose i * (h - i)) ≤
      h * n.choose k * ((h - k) * gap n h + h + gap n h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr : n.choose k * (h + gap n h) ≤ n.choose (k + 1) * h :=
      calc
        _ ≤ n.choose k * (n - k) := Nat.mul_le_mul_left _ (by unfold gap; omega)
        _ = n.choose (k + 1) * (k + 1) := (Nat.choose_succ_right_eq n k).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hk
    rw [sum_range_succ, mul_add]
    refine (Nat.add_le_add_right (ih (by omega)) _).trans ?_
    calc
      _ = n.choose k * (h + gap n h) * ((h - k) * gap n h + h) := by ring
      _ ≤ n.choose (k + 1) * h * ((h - k) * gap n h + h) := Nat.mul_le_mul_right _ hr
      _ = _ := by rw [show h - k = h - (k + 1) + 1 by omega]; ring

theorem weighted (hh : 2 * h ≤ n) :
    gap n h ^ 2 * mass n h ≤ h * (h + gap n h) * n.choose h := by
  have he : mass n h = ∑ i ∈ range h, n.choose i * (h - i) := by
    refine (sum_subset (range_mono (by omega : h ≤ n + 1)) (fun i _ hi => ?_)).symm
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hi)), mul_zero]
  rw [he]
  refine (potential hh h le_rfl).trans_eq ?_
  rw [Nat.sub_self, zero_mul, zero_add]
  ring

private theorem middle_even (m : ℕ) (hm : 4900 ≤ 3 * m + 1) :
    70 * (2 * m).choose m ≤ 2 ^ (2 * m) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow, pow_mul (2 : ℕ) 2 m]
  exact (Nat.mul_le_mul_right (m.centralBinom ^ 2) hm).trans
    (Five.CrestCount.central_sq m)

private theorem middle (hn : 3300 ≤ n) :
    70 * n.choose (n / 2) ≤ 2 ^ n := by
  generalize he : n / 2 = m
  have hc := middle_even m (by omega)
  rcases show n = 2 * m ∨ n = 2 * m + 1 by omega with he | he
  · rwa [he]
  rw [he, ← Nat.choose_symm_half, Nat.choose_succ_succ', pow_succ]
  have ht := Nat.choose_le_middle (m + 1) (2 * m)
  rw [show 2 * m / 2 = m by omega] at ht
  omega

private theorem slide (n h i : ℕ) :
    n.choose h * (n - h).descFactorial i = n.choose (h + i) * (h + 1).ascFactorial i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.descFactorial_succ, Nat.ascFactorial_succ, Nat.sub_sub,
      show h + 1 + i = h + i + 1 by omega, Nat.add_succ]
    calc
      _ = (n.choose h * (n - h).descFactorial i) * (n - (h + i)) := by ring
      _ = n.choose (h + i) * (n - (h + i)) * (h + 1).ascFactorial i := by rw [ih]; ring
      _ = _ := by rw [← Nat.choose_succ_right_eq]; ring

def denom (n h : ℕ) := gap n h ^ 2 * 70 * (n - h).descFactorial (n / 2 - h)
def numer (n h : ℕ) := 2 * 1000000000000 * h * (h + gap n h) *
  (h + 1).ascFactorial (n / 2 - h)

def pass (n h x : ℕ) : Bool :=
  decide (3300 ≤ n ∧ 2 * h ≤ n ∧ numer n h ≤ x * denom n h)

private theorem mass_pass (hp : pass n h x = true) :
    2 * mass n h * 1000000000000 ≤ x * 2 ^ n := by
  rw [pass, decide_eq_true_eq] at hp
  obtain ⟨hn, hh, hx⟩ := hp
  let p := (n - h).descFactorial (n / 2 - h)
  let q := (h + 1).ascFactorial (n / 2 - h)
  have hp : 0 < p := Nat.descFactorial_pos.mpr (by omega)
  have hq : 0 < gap n h := by unfold gap; omega
  have hv : 70 * n.choose h * p ≤ 2 ^ n * q := by
    unfold p q
    rw [mul_assoc, slide, Nat.add_sub_of_le (by omega : h ≤ n / 2), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (middle hn)
  have hd : 0 < denom n h := by change 0 < gap n h ^ 2 * 70 * p; positivity
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    _ = 2 * 1000000000000 * (70 * p) * (gap n h ^ 2 * mass n h) := by
      unfold denom p
      ring
    _ ≤ 2 * 1000000000000 * (70 * p) * (h * (h + gap n h) * n.choose h) :=
      Nat.mul_le_mul_left _ (weighted hh)
    _ = 2 * 1000000000000 * h * (h + gap n h) * (70 * n.choose h * p) := by ring
    _ ≤ 2 * 1000000000000 * h * (h + gap n h) * (2 ^ n * q) := Nat.mul_le_mul_left _ hv
    _ = numer n h * 2 ^ n := by unfold numer q; ring
    _ ≤ x * denom n h * 2 ^ n := Nat.mul_le_mul_right _ hx
    _ = _ := by ring

theorem shortfall_le (hp : pass n h x = true) :
    shortfall h n ≤ x / (1000000000000 : ℝ) := by
  have he : (mass n h : ℝ) = ∑ i ∈ range (n + 1), (n.choose i : ℝ) * ((h - i : ℕ) : ℝ) :=
    by simp only [mass, Nat.cast_sum, Nat.cast_mul]
  rw [shortfall_formula, ← he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast mass_pass hp

theorem surplus_le (hh : h ≤ n) (hp : pass n (n - h) x = true) :
    surplus h n ≤ x / (1000000000000 : ℝ) := by
  refine le_trans (le_of_eq ?_) (shortfall_le hp)
  rw [surplus_formula, shortfall_formula,
    ← sum_range_reflect (fun i => (n.choose i : ℝ) * ((i - h : ℕ) : ℝ)) (n + 1)]
  refine congrArg (2 / (2 : ℝ) ^ n * ·) (sum_congr rfl fun i hi => ?_)
  have hi' := mem_range_succ_iff.mp hi
  rw [Nat.add_sub_cancel, Nat.choose_symm hi', show n - i - h = n - h - i by omega]

end CollatzLocal.Narrow.ForecastTail
end
