module

public import Level.Count.Comparison.CompactLane
public import Level.Count.Base.GateBatchOrder

/-!
# Reading powers from parallel fields

Subtracting a threshold from a spare high bit implements comparison.
Taking differences of adjacent comparisons selects the interval of
sixteen containing each exponent. The last four bits then act on that
field by multiplication by a power of two.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Compact.Lane
open CollatzLocal.Batch

variable {n m t q b : ℕ} {f : ℕ → ℕ}

def flag (t x : ℕ) : ℕ := if t ≤ x then 1 else 0

theorem above_vec (hf : Clean n f) (ht : t ≤ high) :
    above n (vec n f) t = vec n (fun i => flag t (f i)) := by
  have hb : Fits n (fun i => f i + (high - t)) := by
    intro i hi
    have := hf i hi
    change f i + (high - t) < base
    rw [twice]
    omega
  rw [above, copies, mask_eq, vec_sum, vec_mask hb (const_fits (by decide))]
  have he : vec n (fun i => (f i + (high - t)) &&& high) =
      high * vec n (fun i => flag t (f i)) := by
    rw [vec_mul]
    apply vec_congr
    intro i hi
    rw [top_bit (hb i hi)]
    change (if high ≤ f i + (high - t) then high else 0) = high * flag t (f i)
    unfold flag
    split_ifs <;> omega
  rw [he, Nat.mul_div_cancel_left _ (by decide)]

private theorem coarse_vec (hf : Clean n f) (hm : 16 * m ≤ high) :
    coarse n q (vec n f) m =
      vec n (fun i => if f i < 16 * m then 2 ^ (16 * (f i / 16)) % q else 0) := by
  induction m with
  | zero => simp [coarse, vec_zero]
  | succ m ih =>
    have ht : 16 * m ≤ high := by omega
    have hd : ∀ i < n, flag (16 * (m + 1)) (f i) ≤ flag (16 * m) (f i) := by
      intro i _
      unfold flag
      split_ifs <;> omega
    rw [coarse, ih ht, above_vec hf ht, above_vec hf hm, vec_diff hd, vec_mul, vec_sum]
    apply vec_congr
    intro i _
    by_cases h : f i < 16 * m
    · have hh : f i < 16 * (m+1) := by omega
      simp [flag, h, hh, h.not_ge, hh.not_ge]
    by_cases hh : f i < 16 * (m+1)
    · have he : f i / 16 = m := by omega
      simp [flag, h, hh, he, le_of_not_gt h, hh.not_ge]
    · simp [flag, h, hh, le_of_not_gt h, le_of_not_gt hh]

private theorem bit_eq (x b : ℕ) : x &&& 2 ^ b = 2 ^ b * (x / 2 ^ b % 2) := by
  have h := Nat.mod_add_div (x &&& 2 ^ b) (2 ^ b)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.mod_self, Nat.and_zero,
    Nat.div_self (by positivity), Nat.and_one_is_mod, zero_add] at h
  exact h.symm

private theorem bit_vec (hf : Fits n f) (hb : b ≤ 3) :
    bit n (vec n f) b = vec n (fun i => f i / 2 ^ b % 2) := by
  have hc : 2 ^ b < base := (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans_lt (by decide)
  rw [bit, copies, vec_mask hf (const_fits hc)]
  have he : vec n (fun i => f i &&& 2 ^ b) =
      2 ^ b * vec n (fun i => f i / 2 ^ b % 2) := by
    rw [vec_mul]
    exact vec_congr fun _ _ => bit_eq _ _
  rw [he, Nat.mul_div_cancel_left _ (by positivity)]

def scaled (q x b : ℕ) : ℕ := (2 ^ (16 * (x / 16)) % q) * 2 ^ (x % 2 ^ b)

theorem scaled_small (hq : 0 < q) (x : ℕ) (hb : b ≤ 4) :
    scaled q x b < q * 32768 := by
  have hh := (Nat.mod_lt x (by positivity : 0 < 2 ^ b)).trans_le
    (Nat.pow_le_pow_right (by decide) hb)
  have ht : x % 2 ^ b ≤ 15 := by omega
  unfold scaled
  exact (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hq) (by positivity)).trans_le
    (Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide : 0 < 2) ht))

private theorem scaled_succ (x : ℕ) (h : scaled q x b < base) :
    scaled q x (b+1) = scaled q x b +
      (2 ^ (2 ^ b) - 1) * (scaled q x b &&& ((base - 1) * (x / 2 ^ b % 2))) := by
  have he : scaled q x (b+1) = scaled q x b * 2 ^ (2 ^ b * (x / 2 ^ b % 2)) := by
    unfold scaled
    rw [pow_succ 2 b, Nat.mod_mul, pow_add, mul_assoc]
  rw [he]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ b) with ht | ht
  · simp [ht]
  rw [ht, mul_one, mul_one, base_two, Nat.and_two_pow_sub_one_of_lt_two_pow (base_two ▸ h)]
  have hp : 0 < 2 ^ (2 ^ b) := by positivity
  conv_lhs => rw [← Nat.sub_add_cancel hp]
  ring

theorem expand_vec (hf : Clean n f) (hm : 16 * m ≤ high)
    (hl : ∀ i < n, f i < 16 * m) (hq : 0 < q) (hq' : q * 32768 < base) (hb : b ≤ 4) :
    expand n q m (vec n f) b = vec n (fun i => scaled q (f i) b) := by
  induction b with
  | zero =>
    rw [expand, coarse_vec hf hm]
    exact vec_congr fun i hi => by simp [scaled, hl i hi, Nat.mod_one]
  | succ b ih =>
    have hb' : b ≤ 3 := by omega
    have hv : Fits n (fun i => scaled q (f i) b) :=
      fun i _ => (scaled_small hq (f i) (by omega : b ≤ 4)).trans hq'
    have ht : Fits n (fun i => (base - 1) * (f i / 2 ^ b % 2)) := by
      intro i _
      change (base - 1) * (f i / 2 ^ b % 2) < base
      unfold base
      omega
    simp only [expand, ih (by omega), bit_vec hf.fits hb', vec_mul, vec_mask hv ht, vec_sum]
    exact vec_congr fun i hi => (scaled_succ (f i) (hv i hi)).symm

end CollatzLocal.Narrow.Compact.Lane
end
