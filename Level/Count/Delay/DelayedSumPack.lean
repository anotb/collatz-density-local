module

public import Level.Count.Arc.ArcVector

/-!
# Packed positive rows for delayed counts

A row with n fields stores its count-zero coefficient first. Spare bits
in each field make rounding and comparisons independent of neighboring
counts. A masked equality checks the field bound and the row length.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window.Audit
open Diagonal Finset

def B : ℕ := 2 ^ 128

def slot (x j : ℕ) := (x >>> (128 * j)) % B

def fits (a n x : ℕ) : Bool := decide (x &&& ((2 ^ a - 1) * copies B n) = x)

structure Good (a n x : ℕ) : Prop where
  rep : vec B n (slot x) = x
  small : Radix (2 ^ a) n (slot x)

variable {x y a b n k j : ℕ} {f g : ℕ → ℕ}

theorem B_pos : 0 < B := by decide

theorem slot_eq (x j : ℕ) : slot x j = atDigit B x j := by
  rw [slot, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

theorem slot_bound (x j : ℕ) : slot x j < B := Nat.mod_lt _ B_pos

theorem slot_vec (hf : Radix B n f) (hj : j < n) : slot (vec B n f) j = f j := by
  rw [slot_eq, hf.get hj]

theorem expand (ha : a ≤ 128) (hf : Radix (2 ^ a) n f) : Radix B n f :=
  fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) ha)

theorem good_vec (ha : a ≤ 128) (hf : Radix (2 ^ a) n f) : Good a n (vec B n f) where
  rep := vec_congr fun _ hi => slot_vec (expand ha hf) hi
  small := fun _ hi => (slot_vec (expand ha hf) hi).trans_lt (hf _ hi)

theorem fits_good (ha : a ≤ 128) (h : fits a n x = true) : Good a n x := by
  rw [fits, decide_eq_true_eq, copies_eq (by decide : 1 < B)] at h
  have hs : 2 ^ a - 1 < B := by
    have h₁ : 0 < (2 : ℕ)^a := by positivity
    have h₂ : (2 : ℕ)^a ≤ B := Nat.pow_le_pow_right (by decide) ha
    omega
  have hm : Radix B n (fun _ => 2 ^ a - 1) := fun _ _ => hs
  have hx : x < B^n := h.symm.trans_lt ((Nat.and_le_right ..).trans_lt hm.lt)
  have he : vec B n (slot x) = x := by
    simp only [funext (slot_eq x), recover B_pos hx]
  refine ⟨he, fun i hi => ?_⟩
  have hh := congrArg (fun u => slot u i) h
  change slot (x &&& vec B n (fun _ => 2 ^ a - 1)) i = slot x i at hh
  rw [slot_eq, atDigit, B, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow] at hh
  have h₁ : atDigit B (vec B n (fun _ => 2 ^ a - 1)) i = 2^a - 1 := hm.get hi
  rw [atDigit, B, ← pow_mul] at h₁
  rw [h₁] at hh
  exact hh.symm.trans_lt ((Nat.and_le_right ..).trans_lt (Nat.sub_lt (by positivity) (by decide)))

theorem Good.lt (h : Good a n x) : x < B^n :=
  h.rep.symm.trans_lt (Radix.lt (fun i _ => slot_bound x i : Radix B n (slot x)))

theorem Good.outside (h : Good a n x) (hj : n ≤ j) : slot x j = 0 := by
  rw [slot_eq, atDigit, Nat.div_eq_of_lt (h.lt.trans_le (Nat.pow_le_pow_right B_pos hj))]
  simp

theorem Good.pad (h : Good a n x) : vec B (n + 1) (slot x) = x := by
  rw [vec_tail, h.rep, h.outside le_rfl, mul_zero, add_zero]

/-- Parallel rounded division by 2^k. -/
def up (n k x : ℕ) : ℕ := Diagonal.drop 128 n k (x + (2 ^ k - 1) * copies B n)

def raise (k x : ℕ) : ℕ := (x + (2 ^ k - 1)) / 2 ^ k

theorem le_raise (k x : ℕ) : x ≤ raise k x * 2 ^ k := by
  have hk : 0 < (2 : ℕ)^k := by positivity
  rw [raise, show x + (2 ^ k - 1) = x + 2 ^ k - 1 by omega]
  exact (Nat.le_mul_iff_le_left hk).mpr le_rfl

theorem up_vec (hk : k ≤ 126) (hf : Radix (2 ^ 127) n f) :
    up n k (vec B n f) = vec B n (fun i => raise k (f i)) := by
  have hh : Radix B n (fun i => f i + (2 ^ k - 1)) := by
    intro i hi
    have h := hf i hi
    have hs := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
    change f i + (2 ^ k - 1) < 2 ^ 128
    omega
  rw [up, copies_eq (by decide : 1 < B), add_vec]
  exact drop_eq (by decide : 0 < 128) (by omega) hh

def smaller (n x y : ℕ) := x + y - maximum 128 n x y

theorem maximum_vec (hf : Radix (2 ^ 127) n f) (hg : Radix (2 ^ 127) n g) :
    maximum 128 n (vec B n f) (vec B n g) = vec B n (fun i => max (f i) (g i)) :=
  maximum_eq (w := 127) hf hg

theorem smaller_vec (hf : Radix (2 ^ 127) n f) (hg : Radix (2 ^ 127) n g) :
    smaller n (vec B n f) (vec B n g) = vec B n (fun i => min (f i) (g i)) := by
  rw [smaller, maximum_vec hf hg, add_vec,
    sub_vec (fun _ _ => by omega)]
  exact vec_congr fun _ _ => by omega

theorem checked_le (hf : Radix (2 ^ 127) n f) (hg : Radix (2 ^ 127) n g)
    (h : maximum 128 n (vec B n f) (vec B n g) = vec B n g) (hj : j < n) : f j ≤ g j := by
  rw [maximum_vec hf hg] at h
  have hm : Radix (2 ^ 127) n (fun i => max (f i) (g i)) :=
    fun i hi => max_lt (hf i hi) (hg i hi)
  have he := congrArg (fun u => slot u j) h
  exact max_eq_right_iff.mp <| ((slot_vec (expand (by decide) hm) hj).symm.trans he).trans
    (slot_vec (expand (by decide) hg) hj)

/-- One binomial step with upward rounding, from n to n + 1 fields. -/
def mean (n x : ℕ) := up (n + 1) 1 (x + (x <<< 128))

def blur (n x : ℕ) : ℕ → ℕ
  | 0 => x
  | r + 1 => mean (n + r) (blur n x r)

def left (x j : ℕ) := if j = 0 then 0 else slot x (j-1)
def plus (x j : ℕ) := slot x j + left x j

theorem mean_vec (ha : a ≤ 68) (h : Good a n x) :
    mean n x = vec B (n + 1) (fun j => raise 1 (plus x j)) := by
  have hl : vec B (n + 1) (left x) = x <<< 128 := by
    rw [vec_head, Nat.shiftLeft_eq, Nat.mul_comm x, show left x 0 = 0 by simp [left], zero_add]
    rw [show (fun i => left x (i+1)) = slot x by funext i; simp [left], h.rep]
    rfl
  have hf : Radix (2 ^ 127) (n + 1) (plus x) := by
    intro i hi
    have hs (j : ℕ) : slot x j < 2^68 := by
      by_cases hj : j < n
      · exact (h.small _ hj).trans_le (Nat.pow_le_pow_right (by decide) ha)
      rw [h.outside (by omega : n ≤ j)]
      decide
    unfold plus left
    have h₁ := hs i
    have h₂ := hs (i-1)
    split <;> omega
  have he : vec B (n + 1) (plus x) = x + (x <<< 128) := by
    unfold plus
    rw [← add_vec, h.pad, hl]
  rw [mean, ← he, up_vec (by decide : 1 ≤ 126) hf]

theorem mean_small (h : Good a n x) :
    Radix (2 ^ a) (n + 1) (fun j => raise 1 (plus x j)) := by
  intro j hj
  have hs (i : ℕ) : slot x i < 2^a := by
    by_cases hi : i < n
    · exact h.small _ hi
    rw [h.outside (by omega : n ≤ i)]
    positivity
  have h₁ := hs j
  have h₂ := hs (j-1)
  change (slot x j + left x j + 1) / 2 < 2 ^ a
  unfold left
  split <;> omega

theorem blur_good (ha : a ≤ 68) (h : Good a n x) (r : ℕ) : Good a (n + r) (blur n x r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [blur, mean_vec ha ih]
    exact good_vec (by omega) (mean_small ih)

theorem mean_slot (ha : a ≤ 68) (h : Good a n x) (hj : j < n + 1) :
    plus x j ≤ slot (mean n x) j * 2 := by
  rw [mean_vec ha h, slot_vec (expand (by omega) (mean_small h)) hj]
  exact le_raise 1 _

end CollatzLocal.Narrow.Delayed.Window.Audit
end
