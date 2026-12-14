module

public import Level.Count.Arc.ArcPartition

/-!
# Specialized products and radii for 64 coordinates

The elementary product uses the same diagonal extraction as the
general packed multiplication.  Each of the eight subproducts has
eight coordinates.  Fixed widths and explicit natural-number operations
keep the arithmetic visible during kernel reduction.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Diagonal
open Column

def blockEight (x y : ℕ) : ℕ :=
  let spaced := Nat.land (Nat.mul y (copies (B ^ 8) 8)) ((B - 1) * copies (B ^ 9) 8)
  Nat.mod (Nat.land (Nat.mul x spaced) ((B - 1) * copies (B ^ 10) 8)) (B ^ 9 - 1)

def doubleBlock (w : ℕ) (f : ℕ → ℕ → ℕ) (x y : ℕ) : ℕ :=
  let h := B ^ w
  Nat.add (f (Nat.mod x h) (Nat.mod y h))
    (Nat.mul h (f (Nat.div x h) (Nat.div y h)))

def product64Fast (x y : ℕ) : ℕ :=
  doubleBlock 32 (doubleBlock 16 (doubleBlock 8 blockEight)) x y

theorem product64Fast_eq {f g : ℕ → ℕ} (hf : ∀ i < 64, f i ≤ 2 ^ 54)
    (hg : ∀ i < 64, g i ≤ 2 ^ 54) :
    product64Fast (vec B 64 f) (vec B 64 g) =
      product64 (vec B 64 f) (vec B 64 g) := by
  have h₀ : Radix B 64 f := fun i hi => (hf i hi).trans_lt (by decide +kernel)
  have h₁ : Radix B 64 g := fun i hi => (hg i hi).trans_lt (by decide +kernel)
  have h₂ : ∀ i < 64, ∀ j < 64, f i * g j < B :=
    fun i hi j hj => (Nat.mul_le_mul (hf i hi) (hg j hj)).trans_lt (by decide +kernel)
  change blocked 8 3 (vec B 64 f) (vec B 64 g) = _
  exact (blocked_eq (m := 8) (by decide) 3 h₀ h₁ h₂).trans
    (blocked_eq (m := 16) (by decide) 2 h₀ h₁ h₂).symm

end CollatzLocal.Narrow.Diagonal

namespace CollatzLocal.Narrow.Column
open Diagonal

def rowCopies64 : ℕ := copies B 64

def larger64 (x y : ℕ) : ℕ :=
  let h := 2 ^ 127
  let m := Nat.mul h rowCopies64
  let t := Nat.div (Nat.land (Nat.sub (Nat.add m x) y) m) h
  let sel := Nat.mul (h - 1) t
  Nat.sub (Nat.add y (Nat.land x sel)) (Nat.land y sel)

def distance64 (x y : ℕ) : ℕ :=
  Nat.sub (Nat.mul 2 (larger64 x y)) (Nat.add x y)

def turnRow64 (a b : ℕ) (p : Pair ℕ) : Pair ℕ :=
  ⟨Nat.add (Nat.mul a p.x) (Nat.mul b p.y), distance64 (Nat.mul a p.y) (Nat.mul b p.x)⟩

def magnitude64Fast (p : Pair ℕ) : ℕ :=
  let c := Nat.mul (2 ^ 51) rowCopies64
  let x := distance64 p.x c
  let y := distance64 p.y c
  let z := larger64 x y
  let s : Pair ℕ := ⟨z, Nat.sub (Nat.add x y) z⟩
  let v := turnRow64 6399 160 (turnRow64 1599 80 (turnRow64 399 40
    (turnRow64 99 20 (turnRow64 12 5 s))))
  let u := Nat.mul 1094182 (Nat.add (Nat.mul 6399 v.x) (Nat.mul 80 v.y))
  Nat.add (Nat.land (Nat.shiftRight u 75) (Nat.mul (2 ^ 53 - 1) rowCopies64)) rowCopies64

def batchMulFast (k l : ℕ) (p q : Pair ℕ) : Pair ℕ :=
  let a := product64Fast p.x q.x
  let b := product64Fast p.y q.y
  let c := product64Fast (Nat.add p.x p.y) (Nat.add q.x q.y)
  let re := Nat.add (Nat.add a (Nat.mul l p.y)) (Nat.mul k q.y)
  let im := Nat.add (Nat.add a b) (Nat.mul l (Nat.add p.x p.y))
  ⟨Nat.sub (Nat.add re (Nat.mul (8 * k * l) rowCopies64))
      (Nat.add (Nat.add b (Nat.mul l p.x)) (Nat.mul k q.x)),
    Nat.sub (Nat.add c (Nat.mul (10 * k * l) rowCopies64))
      (Nat.add im (Nat.mul k (Nat.add q.x q.y)))⟩

def component64 (x y : ℕ) : ℕ :=
  let u := Nat.add (Nat.mul (2 ^ 48) x) y
  Nat.sub (Nat.land (Nat.shiftRight u 49) (Nat.mul (2 ^ 79 - 1) rowCopies64))
    (Nat.mul (15 * 2 ^ 50) rowCopies64)

def batchFast (a b z : Pair ℕ) : Pair ℕ :=
  let c := batchMulFast (2 ^ 51) (2 ^ 49) b z
  ⟨component64 a.x c.x, component64 a.y c.y⟩

theorem magnitude64Fast_eq (p : Pair ℕ) : magnitude64Fast p = magnitude 64 p := by
  rfl

theorem batchMulFast_eq {k l : ℕ} (hk : k ≤ 2 ^ 51) (hl : l ≤ 2 ^ 51)
    {P Q : ℕ → Pair ℤ} (hp : ∀ i < 64, Box k (P i)) (hq : ∀ i < 64, Box l (Q i)) :
    batchMulFast k l (packed 128 64 k P) (packed 128 64 l Q) =
      batchMul k l (packed 128 64 k P) (packed 128 64 l Q) := by
  let a (i : ℕ) := code k (P i).x
  let b (i : ℕ) := code k (P i).y
  let c (i : ℕ) := code l (Q i).x
  let d (i : ℕ) := code l (Q i).y
  have ha (i : ℕ) (hi : i < 64) : a i ≤ 2 * k := code_le (hp i hi).1
  have hb (i : ℕ) (hi : i < 64) : b i ≤ 2 * k := code_le (hp i hi).2
  have hc (i : ℕ) (hi : i < 64) : c i ≤ 2 * l := code_le (hq i hi).1
  have hd (i : ℕ) (hi : i < 64) : d i ≤ 2 * l := code_le (hq i hi).2
  have h₁ := product64Fast_eq (f := a) (g := c)
    (fun i hi => (ha i hi).trans (by omega)) (fun i hi => (hc i hi).trans (by omega))
  have h₂ := product64Fast_eq (f := b) (g := d)
    (fun i hi => (hb i hi).trans (by omega)) (fun i hi => (hd i hi).trans (by omega))
  have h₃ : product64Fast (Nat.add (vec B 64 a) (vec B 64 b))
      (Nat.add (vec B 64 c) (vec B 64 d)) =
      product64 (vec B 64 a + vec B 64 b) (vec B 64 c + vec B 64 d) := by
    change product64Fast (vec B 64 a + vec B 64 b) (vec B 64 c + vec B 64 d) = _
    rw [add_vec, add_vec]
    exact product64Fast_eq
      (fun i hi => (Nat.add_le_add (ha i hi) (hb i hi)).trans (by omega))
      (fun i hi => (Nat.add_le_add (hc i hi) (hd i hi)).trans (by omega))
  change batchMulFast k l ⟨vec B 64 a, vec B 64 b⟩ ⟨vec B 64 c, vec B 64 d⟩ =
    batchMul k l ⟨vec B 64 a, vec B 64 b⟩ ⟨vec B 64 c, vec B 64 d⟩
  simp only [batchMulFast, h₁, h₂, h₃]
  rfl

theorem batchFast_eq {A F Z : ℕ → Pair ℤ}
    (_ha : ∀ i < 64, Box (2 ^ 51) (A i)) (hf : ∀ i < 64, Box (2 ^ 51) (F i))
    (hz : ∀ i < 64, Box (2 ^ 49) (Z i))
    (_ho : ∀ i < 64, Box (2 ^ 51) (child (A i) (F i) (Z i))) :
    batchFast (packed 128 64 (2 ^ 51) A) (packed 128 64 (2 ^ 51) F) (packed 128 64 (2 ^ 49) Z) =
      batch (packed 128 64 (2 ^ 51) A) (packed 128 64 (2 ^ 51) F) (packed 128 64 (2 ^ 49) Z) := by
  rw [batchFast, batchMulFast_eq le_rfl (by decide) hf hz]
  rfl

end CollatzLocal.Narrow.Column
end
