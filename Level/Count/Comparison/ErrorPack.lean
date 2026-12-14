module

public import Level.Count.Base.GateBatchFields

/-!
# Simultaneous updates of stopped count moments

One 64-bit digit holds a probability, slope, offset or first-hit charge
scaled by 2^48. Rounding is upward. Adding the lowest bit to each digit
before division by two makes that division exact on the whole vector.
The digit bounds below apply before the barrier mask.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Pack
open Batch

def scale : ℕ := 281474976710656

def edge (c h : ℕ) : ℕ := (665 * (h + c) + 1053) / 1054

set_option exponentiation.threshold 25000 in
/-- The consecutive convergents 1054/665 and 24727/15601 of log₂ 3
leave no intervening slope with denominator at most 10000. -/
theorem edge_iff {i : ℕ} (hi : i ≤ 10000) (c h : ℕ) :
    i < edge c h ↔ 3 ^ i < 2 ^ (h + c) := by
  unfold edge
  constructor
  · intro hs
    by_cases hz : i = 0
    · rw [hz, pow_zero]
      exact Nat.one_lt_pow (by omega) (by decide)
    have he : 24727 * i ≤ 15601 * (h + c) := by omega
    apply lt_of_not_ge
    intro hle
    apply (Nat.pow_le_pow_left hle 15601).not_gt
    rw [← pow_mul, ← pow_mul, Nat.mul_comm i, pow_mul]
    calc
      (3 ^ 15601) ^ i < (2 ^ 24727) ^ i := Nat.pow_lt_pow_left (by decide +kernel) hz
      _ ≤ 2 ^ ((h + c) * 15601) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro hs
    have he : 2 ^ (1054 * i) < 2 ^ ((h + c) * 665) := by
      rw [pow_mul, pow_mul]
      exact (Nat.pow_le_pow_left (show 2 ^ 1054 ≤ 3 ^ 665 by decide +kernel) i).trans_lt
        (by rw [← pow_mul, Nat.mul_comm 665, pow_mul]; exact Nat.pow_lt_pow_left hs (by decide))
    have := (Nat.pow_lt_pow_iff_right (by decide : (1 : ℕ) < 2)).mp he
    omega

structure Row where
  p : ℕ
  b : ℕ
  y : ℕ
  t : ℕ

def empty : Row := ⟨0, 0, 0, 0⟩
def init : Row := ⟨scale, scale, 0, 0⟩

def prev (f : ℕ → Row) : ℕ → Row
  | 0 => empty
  | i + 1 => f i

def half (x : ℕ) := (x + 1) / 2

def step (k i : ℕ) (x z : Row) : Row :=
  let p := half (x.p + z.p)
  let b := half (half (x.b + 3 * z.b))
  let y := half (x.y + z.y + z.b)
  if i < k then ⟨p, b, y, x.t⟩ else ⟨0, 0, 0, x.t + p⟩

def cell (c : ℕ) : ℕ → ℕ → Row
  | 0, i => if i = 0 then init else empty
  | h + 1, i => step (edge c (h + 1)) i (cell c h i) (prev (cell c h) i)

def up (n x : ℕ) := (x + (x &&& repeatOnes n)) / 2

def advance (n k : ℕ) (x : Row) : Row :=
  let p := up n (x.p + base * x.p)
  let b := up n (up n (x.b + 3 * (base * x.b)))
  let y := up n (x.y + base * x.y + base * x.b)
  let keep := p % bound k
  ⟨keep, b % bound k, y % bound k, x.t + (p - keep)⟩

def packed (c : ℕ) : ℕ → Row
  | 0 => init
  | h + 1 => advance (h + 2) (edge c (h + 1)) (packed c h)

variable {c i h n k : ℕ} {f : ℕ → ℕ}

def Small (h : ℕ) (x : Row) : Prop :=
  x.p ≤ scale ∧ x.b ≤ scale ∧ x.y ≤ scale * h ∧ x.t ≤ scale * h

private theorem empty_small (h : ℕ) : Small h empty := by simp [Small, empty]

private theorem step_small {x z : Row} (hx : Small h x) (hz : Small h z) :
    Small (h + 1) (step k i x z) := by
  simp only [Small, step, half, scale] at *
  split <;> simp_all only <;> omega

theorem small (c h i : ℕ) : Small h (cell c h i) := by
  induction h generalizing i with
  | zero => rw [cell]; split <;> simp [Small, init, empty]
  | succ h ih =>
    rw [cell]
    apply step_small (ih i)
    cases i with
    | zero => exact empty_small _
    | succ i => exact ih i

theorem small_prev (c h i : ℕ) : Small h (prev (cell c h) i) := by
  cases i with
  | zero => exact empty_small _
  | succ i => exact small c h i

theorem support (hi : h < i) (c : ℕ) : cell c h i = empty := by
  induction h generalizing i with
  | zero => rw [cell, ite_eq_right (by omega)]
  | succ h ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [cell, prev, ih (by omega), ih (by omega)]
    simp only [step]
    split <;> rfl

private theorem up_vec (hf : Fits n f) :
    up n (vec n f) = vec n (fun i => half (f i)) := by
  have he : vec n f + (vec n f &&& repeatOnes n) = 2 * vec n (fun i => half (f i)) := by
    rw [Batch.ones, vec_mask hf (const_fits (by decide)), vec_sum, vec_mul]
    refine vec_congr fun i _ => ?_
    rw [Nat.and_one_is_mod, half]
    omega
  rw [up, he, Nat.mul_div_cancel_left _ (by decide)]

theorem trim_vec (hf : Fits n f) (k : ℕ) :
    vec n f % bound k = vec n (fun i => if i < k then f i else 0) := by
  rw [bound_pow]
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    by_cases h : n < k
    · rw [Nat.mod_eq_of_lt ((vec_lt hf).trans_le (Nat.pow_le_pow_right base_pos h))]
      exact vec_congr fun i hi => (ite_eq_left (by omega : i < k)).symm
    have hd : base ^ k ∣ base ^ n * f n :=
      dvd_mul_of_dvd_left (pow_dvd_pow base (by omega : k ≤ n)) _
    rw [vec_last, vec_last, ite_eq_right h, mul_zero, add_zero, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod, ih (fun i hi => hf i (by omega))]

private theorem vec_more (he : f n = 0) : vec n f = vec (n + 1) f := by
  rw [vec_last, he, mul_zero, add_zero]

private theorem vec_prev (f : ℕ → Row) (g : Row → ℕ) (hg : g empty = 0) (n : ℕ) :
    base * vec n (fun i => g (f i)) = vec (n + 1) (fun i => g (prev f i)) := by
  rw [vec_step]
  simp only [prev, hg, zero_add]

private theorem fit_half (hf : Fits n f) : Fits n (fun i => half (f i)) := by
  intro i hi
  specialize hf i hi
  change half (f i) < base
  rw [half]
  omega

def vector (c h : ℕ) : Row :=
  ⟨vec (h + 1) (fun i => (cell c h i).p), vec (h + 1) (fun i => (cell c h i).b),
    vec (h + 1) (fun i => (cell c h i).y), vec (h + 1) (fun i => (cell c h i).t)⟩

private theorem p_fit (c h : ℕ) : Fits (h + 2)
    (fun i => (cell c h i).p + (prev (cell c h) i).p) := by
  intro i _
  dsimp only
  have h₁ := (small c h i).1
  have h₂ := (small_prev c h i).1
  unfold scale at *
  unfold base
  omega

private theorem b_fit (c h : ℕ) : Fits (h + 2)
    (fun i => (cell c h i).b + 3 * (prev (cell c h) i).b) := by
  intro i _
  dsimp only
  have h₁ := (small c h i).2.1
  have h₂ := (small_prev c h i).2.1
  unfold scale at *
  unfold base
  omega

private theorem y_fit (c : ℕ) (hh : h < 10000) : Fits (h + 2)
    (fun i => (cell c h i).y + (prev (cell c h) i).y + (prev (cell c h) i).b) := by
  intro i _
  dsimp only
  have h₁ := (small c h i).2.2.1
  have h₂ := small_prev c h i
  unfold Small at h₂
  unfold scale at *
  unfold base
  omega

private theorem advance_eq (c : ℕ) (hh : h < 10000) :
    advance (h + 2) (edge c (h + 1)) (vector c h) = vector c (h + 1) := by
  have hp := vec_more (f := fun i => (cell c h i).p) (n := h + 1)
    (by rw [support (Nat.lt_succ_self h) c]; rfl)
  have hb := vec_more (f := fun i => (cell c h i).b) (n := h + 1)
    (by rw [support (Nat.lt_succ_self h) c]; rfl)
  have hy := vec_more (f := fun i => (cell c h i).y) (n := h + 1)
    (by rw [support (Nat.lt_succ_self h) c]; rfl)
  have ht := vec_more (f := fun i => (cell c h i).t) (n := h + 1)
    (by rw [support (Nat.lt_succ_self h) c]; rfl)
  have hp' := vec_prev (cell c h) Row.p rfl (h + 1)
  have hb' := vec_prev (cell c h) Row.b rfl (h + 1)
  have hy' := vec_prev (cell c h) Row.y rfl (h + 1)
  have fp := p_fit c h
  have fb := b_fit c h
  have fy := y_fit c hh
  simp only [advance, vector, hp', hb', hy']
  rw [hp, hb, hy, ht]
  simp only [vec_mul, vec_sum, up_vec fp, up_vec fb, up_vec (fit_half fb), up_vec fy,
    trim_vec (fit_half fp), trim_vec (fit_half (fit_half fb)), trim_vec (fit_half fy)]
  rw [vec_diff (by intro i _; split <;> omega), vec_sum]
  congr 1 <;> refine vec_congr fun i _ => ?_ <;> rw [cell] <;> simp only [step] <;>
    split <;> simp

theorem packed_eq (c : ℕ) (hh : h ≤ 10000) : packed c h = vector c h := by
  induction h with
  | zero => simp [packed, vector, vec, cell, init]
  | succ h ih => rw [packed, ih (by omega), advance_eq c hh]

def readHead (x : Row) (i : ℕ) : Row :=
  ⟨digit x.p i, digit x.b i, digit x.y i, digit x.t i⟩

theorem read_packed (c : ℕ) (hh : h ≤ 10000) (hi : i ≤ h) :
    readHead (packed c h) i = cell c h i := by
  rw [packed_eq c hh]
  have hf (g : Row → ℕ) (hg : ∀ x, Small h x → g x < base) :
      digit (vec (h + 1) (fun j => g (cell c h j))) i = g (cell c h i) :=
    digit_vec (fun j _ => hg _ (small c h j)) (Nat.lt_succ_of_le hi)
  have hp := hf Row.p (by intro x hx; unfold Small scale at hx; unfold base; omega)
  have hb := hf Row.b (by intro x hx; unfold Small scale at hx; unfold base; omega)
  have hy := hf Row.y (by intro x hx; unfold Small scale at hx; unfold base; omega)
  have ht := hf Row.t (by intro x hx; unfold Small scale at hx; unfold base; omega)
  simp only [readHead, vector, hp, hb, hy, ht]

end CollatzLocal.Narrow.Pack
end
