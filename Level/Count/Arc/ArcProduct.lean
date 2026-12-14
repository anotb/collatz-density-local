module

public import Level.Count.Arc.ArcVector

/-!
# Signed planar products on packed rows

Store an integer coordinate x with a nonnegative offset k as k+x.
Three parallel products recover both signed coordinates after complex
multiplication. The output offset is 8 k l.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Column
open Diagonal

structure Pair (α : Type) where
  x : α
  y : α

def multiply (p q : Pair ℤ) : Pair ℤ :=
  ⟨p.x*q.x - p.y*q.y, p.x*q.y + p.y*q.x⟩

def Box (k : ℕ) (p : Pair ℤ) : Prop := |p.x| ≤ k ∧ |p.y| ≤ k
def code (k : ℕ) (x : ℤ) : ℕ := ((k : ℤ) + x).toNat

def packed (w n k : ℕ) (p : ℕ → Pair ℤ) : Pair ℕ :=
  ⟨vec (2^w) n (fun i => code k (p i).x), vec (2^w) n (fun i => code k (p i).y)⟩

def mul (w n k l : ℕ) (p q : Pair ℕ) : Pair ℕ :=
  let a := times w n p.x q.x
  let b := times w n p.y q.y
  let c := times w n (p.x+p.y) (q.x+q.y)
  let ones := copies (2^w) n
  ⟨(a + l*p.y + k*q.y + 8*k*l*ones) - (b + l*p.x + k*q.x),
   (c + 10*k*l*ones) - (a+b + l*(p.x+p.y) + k*(q.x+q.y))⟩

variable {k l w n : ℕ} {p q : Pair ℤ}

theorem code_cast {x : ℤ} (hx : |x| ≤ k) : (code k x : ℤ) = k+x := by
  rw [code, Int.toNat_of_nonneg (by have hh := (abs_le.mp hx).1; omega)]

theorem code_le {x : ℤ} (hx : |x| ≤ k) : code k x ≤ 2*k := by
  have h : (code k x : ℤ) ≤ 2*k := by rw [code_cast hx]; have := (abs_le.mp hx).2; omega
  exact_mod_cast h

theorem Box.mul (hp : Box k p) (hq : Box l q) : Box (8*k*l) (multiply p q) := by
  have h {x y : ℤ} (hx : |x| ≤ k) (hy : |y| ≤ l) : |x*y| ≤ (k : ℤ)*l := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  have ht : (k : ℤ)*l + (k : ℤ)*l ≤ ((8*k*l : ℕ) : ℤ) := by
    push_cast
    nlinarith [show (0:ℤ) ≤ k*(l:ℤ) by positivity]
  exact ⟨(abs_sub _ _).trans ((add_le_add (h hp.1 hq.1) (h hp.2 hq.2)).trans ht),
    (abs_add_le _ _).trans ((add_le_add (h hp.1 hq.2) (h hp.2 hq.1)).trans ht)⟩

private theorem real_part (hp : Box k p) (hq : Box l q) :
    code k p.x * code l q.x + l * code k p.y + k * code l q.y + 8*k*l =
    code k p.y * code l q.y + l * code k p.x + k * code l q.x +
      code (8*k*l) (multiply p q).x := by
  have h := (hp.mul hq).1
  apply Int.ofNat_inj.mp
  push_cast
  rw [code_cast hp.1, code_cast hp.2, code_cast hq.1, code_cast hq.2, code_cast h]
  simp only [multiply]
  push_cast
  ring

private theorem imag_part (hp : Box k p) (hq : Box l q) :
    (code k p.x + code k p.y) * (code l q.x + code l q.y) + 10*k*l =
    code k p.x * code l q.x + code k p.y * code l q.y +
      l * (code k p.x + code k p.y) + k * (code l q.x + code l q.y) +
      code (8*k*l) (multiply p q).y := by
  have h := (hp.mul hq).2
  apply Int.ofNat_inj.mp
  push_cast
  rw [code_cast hp.1, code_cast hp.2, code_cast hq.1, code_cast hq.2, code_cast h]
  simp only [multiply]
  push_cast
  ring

private theorem small_mul (hk : 0 < k) (hcap : 16*k*l < 2^w) (hw : 0 < w) (hn : 0 < n)
    {f g : ℕ → ℕ} (hf : ∀ i < n, f i ≤ 4*k) (hg : ∀ i < n, g i ≤ 4*l) :
    times w n (vec (2^w) n f) (vec (2^w) n g) = vec (2^w) n (fun i => f i * g i) := by
  have h : 4*k*(4*l) < 2^w := by rw [show 4*k*(4*l) = 16*k*l by ring]; exact hcap
  exact times_eq hw hn (fun i hi => (hg i hi).trans_lt
    ((le_mul_of_one_le_left (Nat.zero_le _) (by omega : 1 ≤ 4*k)).trans_lt h))
    (fun i hi j hj => (Nat.mul_le_mul (hf i hi) (hg j hj)).trans_lt h)

private theorem difference {f g r : ℕ → ℕ} {b : ℕ}
    (h : ∀ i < n, f i = g i + r i) : vec b n f - vec b n g = vec b n r := by
  rw [vec_congr h, ← add_vec, Nat.add_sub_cancel_left]

theorem mul_eq (hk : 0 < k) (hcap : 16*k*l < 2^w) (hw : 0 < w) (hn : 0 < n)
    {P Q : ℕ → Pair ℤ} (hp : ∀ i < n, Box k (P i)) (hq : ∀ i < n, Box l (Q i)) :
    mul w n k l (packed w n k P) (packed w n l Q) =
      packed w n (8*k*l) (fun i => multiply (P i) (Q i)) := by
  let a (i : ℕ) := code k (P i).x
  let b (i : ℕ) := code k (P i).y
  let c (i : ℕ) := code l (Q i).x
  let d (i : ℕ) := code l (Q i).y
  have ha (i : ℕ) (hi : i < n) : a i ≤ 2*k := code_le (hp i hi).1
  have hb (i : ℕ) (hi : i < n) : b i ≤ 2*k := code_le (hp i hi).2
  have hc (i : ℕ) (hi : i < n) : c i ≤ 2*l := code_le (hq i hi).1
  have hd (i : ℕ) (hi : i < n) : d i ≤ 2*l := code_le (hq i hi).2
  have h₁ := small_mul hk hcap hw hn (f := a) (g := c)
    (fun i hi => (ha i hi).trans (by omega)) (fun i hi => (hc i hi).trans (by omega))
  have h₂ := small_mul hk hcap hw hn (f := b) (g := d)
    (fun i hi => (hb i hi).trans (by omega)) (fun i hi => (hd i hi).trans (by omega))
  have h₃ := small_mul hk hcap hw hn (f := fun i => a i + b i) (g := fun i => c i + d i)
    (fun i hi => (Nat.add_le_add (ha i hi) (hb i hi)).trans (by omega))
    (fun i hi => (Nat.add_le_add (hc i hi) (hd i hi)).trans (by omega))
  have ht : 1 < (2:ℕ)^w := Nat.one_lt_pow hw.ne' (by decide)
  change mul w n k l ⟨vec (2^w) n a,vec (2^w) n b⟩ ⟨vec (2^w) n c,vec (2^w) n d⟩ = _
  simp only [mul, packed, add_vec, h₁, h₂, h₃, copies_eq ht, scale]
  congr 1
  · exact difference fun i hi => real_part (hp i hi) (hq i hi)
  · exact difference fun i hi => imag_part (hp i hi) (hq i hi)

end CollatzLocal.Narrow.Column
end

/-!
# A fifth reflection for a single 13-bit cell mask

The angle after five reflections has slope at most 160/6399. The
integer multiplier 1094182 rounds the conversion to the original
units upward, with a denominator of 2^75.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Radial

def final (p : ℕ × ℕ) : ℕ × ℕ := rotate 6399 160 (steps p)

def radius (x y : ℕ) : ℕ :=
  let v := final (x,y)
  ((1094182 * (6399*v.1 + 80*v.2)) >>> 75) + 1

theorem final_slope (p : ℕ × ℕ) (hp : p.2 ≤ p.1) :
    6399*(final p).2 ≤ 160*(final p).1 := by
  have hh (q : ℕ × ℕ) (h : 1599*q.2 ≤ 80*q.1) :
      6399*(rotate 6399 160 q).2 ≤ 160*(rotate 6399 160 q).1 := by
    simp only [rotate,dist]
    omega
  exact hh _ (steps_slope p hp)

theorem final_square (p : ℕ × ℕ) : square (final p) = 5395705750513^2 * square p := by
  rw [final, rotate_square, steps_square]
  ring

theorem radius_bound : Upper radius := by
  intro x y h
  let v := final (x,y)
  have he : 6399*v.2 ≤ 160*v.1 := final_slope _ h
  have hv : 6399^2 * square v ≤ (6399*v.1 + 80*v.2)^2 := by
    rw [square]
    nlinarith only [Nat.mul_le_mul_right v.2 he]
  have ht : 6399*v.1 + 80*v.2 ≤ 34527121097532687 * radius x y := by
    rw [radius, Nat.shiftRight_eq_div_pow]
    change 6399*v.1 + 80*v.2 ≤ 34527121097532687 *
      (1094182 * (6399*v.1 + 80*v.2) / 2^75 + 1)
    omega
  have hl := hv.trans (Nat.pow_le_pow_left ht 2)
  unfold v at hl
  rw [final_square, ← Nat.mul_assoc, mul_pow 34527121097532687] at hl
  exact Nat.le_of_mul_le_mul_left hl (by decide)

end CollatzLocal.Narrow.Radial
end
