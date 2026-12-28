module
public import D37MeanCrop
import Mathlib.Tactic.IntervalCases

/-! Child values over whole coarse cells, with the counts aligned by date. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open _root_.CollatzLocal.Batch Finset
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

variable {t c w i k n P Q : ℕ}

theorem band_le (f : ℕ → ℕ) (h c w : ℕ) : band f h c w ≤ f c := by
  simp only [band,less]
  split
  · exact le_rfl
  split <;> omega

theorem min4_lt {f : ℕ → ℕ} (h : ∀ i, f i < cap) (c w : ℕ) : min4 f c w < cap := by
  have := h c
  unfold min4
  split_ifs <;> omega

theorem min4_le {f : ℕ → ℕ} (hw : w ≤ 3) (hi : c ≤ i) (hi' : i ≤ c+w) :
    min4 f c w ≤ f i := by
  have he : i=c ∨ i=c+1 ∨ i=c+2 ∨ i=c+3 := by omega
  rcases he with rfl|rfl|rfl|rfl <;> unfold min4 <;> split_ifs <;> omega

def bandAt (t c w i : ℕ) := min4 (fun j => digit (actual (t+1) j) i) c w

theorem band_eq (hl : 67 ≤ t) (ht : t < 588) (c : ℕ) (hw : w ≤ 2) :
    band (actual (t+1)) (guard t) c w = vec (width t+2) (bandAt t c w) := by
  obtain ⟨_,_,_,h⟩ := extras hl ht
  have hh (j : ℕ) : actual (t+1) j =
      vec (width t+2) (digit (actual (t+1) j)) :=
    (vec_digit ((state_lt (by omega : 67≤t+1) j).trans_le
      (Nat.pow_le_pow_right base_pos (by omega : width (t+1) ≤ width t+2)))).symm
  have hq (j : ℕ) : Small (width t+2) (digit (actual (t+1) j)) :=
    fun i _ => state_small (by omega) j i
  rw [eq_guard]
  interval_cases w
  · exact hh c
  · change less (Batch.mask (width t+2)) (actual (t+1) c) (actual (t+1) (c+1)) = _
    rw [hh c, hh (c+1),less_eq (hq c) (hq (c+1))]
    rfl
  change less (Batch.mask (width t+2)) (less (Batch.mask (width t+2))
    (actual (t+1) c) (actual (t+1) (c+1))) (actual (t+1) (c+2)) = _
  rw [hh c,hh (c+1),hh (c+2),less_eq (hq c) (hq (c+1)),
    less_eq (small_min (hq c) _) (hq (c+2))]
  rfl

theorem band_small (hl : 67 ≤ t) (ht : t < 588) (c : ℕ) (hw : w ≤ 2) (i : ℕ) :
    digit (band (actual (t+1)) (guard t) c w) i < cap := by
  have hs : Small (width t+2) (bandAt t c w) :=
    fun i _ => min4_lt (fun j => state_small (by omega : 67≤t+1) j i) c w
  rw [band_eq hl ht c hw]
  rcases lt_or_ge i (width t+2) with hi|hi
  · rw [digit_vec hs.fits hi]
    exact hs _ hi
  rw [digit_above (vec_lt hs.fits) hi]
  exact cap_pos

theorem band_get (hl : 67 ≤ t) (ht : t < 588) (c : ℕ) (hw : w ≤ 2)
    (hi : i < width t+2) :
    digit (band (actual (t+1)) (guard t) c w) i = bandAt t c w i := by
  have hs : Small (width t+2) (bandAt t c w) :=
    fun i _ => min4_lt (fun j => state_small (by omega : 67≤t+1) j i) c w
  rw [band_eq hl ht c hw,digit_vec hs.fits hi]

theorem shift_right (A i k : ℕ) :
    digit (A >>> (64*k)) i = digit A (i+k) := by
  rw [digit,digit,Nat.shiftRight_eq_div_pow,pow_mul,← base_two,Nat.div_div_eq_div_mul,
    Nat.mul_comm,← pow_add]

theorem shift_left (A i k : ℕ) :
    digit (A <<< (64*k)) i = if i < k then 0 else digit A (i-k) := by
  rw [digit,Nat.shiftLeft_eq,pow_mul,← base_two]
  split
  · next hi =>
    obtain ⟨r,hr⟩ : ∃ r, k=i+(r+1) := ⟨k-i-1,by omega⟩
    rw [hr,pow_add,Nat.mul_left_comm,Nat.mul_div_cancel_left _ (pow_pos base_pos i),
      pow_succ,← Nat.mul_assoc,Nat.mul_mod_left]
  next hi =>
    have he : base^i = base^(i-k)*base^k := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
    rw [he,Nat.mul_div_mul_right _ _ (pow_pos base_pos k)]
    rfl

theorem shift_bound (hx : P < base^n) (hk : n+k ≤ i) :
    P <<< (64*k) < base^i := by
  rw [Nat.shiftLeft_eq,pow_mul,← base_two]
  have hh := Nat.mul_lt_mul_of_pos_right hx (pow_pos base_pos k)
  rw [← pow_add] at hh
  exact hh.trans_le (Nat.pow_le_pow_right base_pos hk)

theorem right_bound (hx : P < base^n) (k : ℕ) : P >>> k < base^n := by
  rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.div_le_self _ _).trans_lt hx

theorem shift_small (hf : ∀ i, digit P i < cap) (n k : ℕ) :
    Small n (digit (P <<< (64*k))) := by
  intro i _
  rw [shift_left]
  split
  · exact cap_pos
  exact hf _

#print axioms min4_le
#print axioms band_eq
#print axioms shift_right
#print axioms shift_left
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
