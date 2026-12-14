module

public import Level.Count.Comparison.CompactShortMul

/-!
# Packed arithmetic for the 128-column trace

Two groups of 64 coordinates share a radix of 2^128. Splitting each of the
three real products at this boundary keeps the elementary multiplications
at eight coordinates. Rounding and the radius estimate use whole rows.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Twin
open Diagonal
open Column (B Pair Box child code code_le packed)

def product (x y : ℕ) : ℕ := doubleBlock 64 product64Fast x y

theorem product_eq {f g : ℕ → ℕ} (hf : ∀ i < 128, f i ≤ 2 ^ 54)
    (hg : ∀ i < 128, g i ≤ 2 ^ 54) :
    product (vec B 128 f) (vec B 128 g) =
      times 128 128 (vec B 128 f) (vec B 128 g) := by
  have h₀ : Radix B 128 f := fun i hi => (hf i hi).trans_lt (by decide +kernel)
  have h₁ : Radix B 128 g := fun i hi => (hg i hi).trans_lt (by decide +kernel)
  have h₂ : ∀ i < 128, ∀ j < 128, f i * g j < B :=
    fun i hi j hj => (Nat.mul_le_mul (hf i hi) (hg j hj)).trans_lt (by decide +kernel)
  rw [times_eq (by decide : 0 < 128) (by decide) h₁ h₂]
  change blocked 8 4 (vec B 128 f) (vec B 128 g) = _
  exact blocked_eq (m := 8) (by decide) 4 h₀ h₁ h₂

def rowCopies : ℕ := copies B 128

def larger (x y : ℕ) : ℕ :=
  let h := 2 ^ 127
  let m := Nat.mul h rowCopies
  let t := Nat.div (Nat.land (Nat.sub (Nat.add m x) y) m) h
  let sel := Nat.mul (h - 1) t
  Nat.sub (Nat.add y (Nat.land x sel)) (Nat.land y sel)

def distance (x y : ℕ) : ℕ :=
  Nat.sub (Nat.mul 2 (larger x y)) (Nat.add x y)

def turnRow (a b : ℕ) (p : Pair ℕ) : Pair ℕ :=
  ⟨Nat.add (Nat.mul a p.x) (Nat.mul b p.y), distance (Nat.mul a p.y) (Nat.mul b p.x)⟩

def magnitude (p : Pair ℕ) : ℕ :=
  let c := Nat.mul (2 ^ 51) rowCopies
  let x := distance p.x c
  let y := distance p.y c
  let z := larger x y
  let s : Pair ℕ := ⟨z, Nat.sub (Nat.add x y) z⟩
  let v := turnRow 6399 160 (turnRow 1599 80 (turnRow 399 40
    (turnRow 99 20 (turnRow 12 5 s))))
  let u := Nat.mul 1094182 (Nat.add (Nat.mul 6399 v.x) (Nat.mul 80 v.y))
  Nat.add (Nat.land (Nat.shiftRight u 75) (Nat.mul (2 ^ 53 - 1) rowCopies)) rowCopies

def batchMul (k l : ℕ) (p q : Pair ℕ) : Pair ℕ :=
  let a := product p.x q.x
  let b := product p.y q.y
  let c := product (Nat.add p.x p.y) (Nat.add q.x q.y)
  let re := Nat.add (Nat.add a (Nat.mul l p.y)) (Nat.mul k q.y)
  let im := Nat.add (Nat.add a b) (Nat.mul l (Nat.add p.x p.y))
  ⟨Nat.sub (Nat.add re (Nat.mul (8 * k * l) rowCopies))
      (Nat.add (Nat.add b (Nat.mul l p.x)) (Nat.mul k q.x)),
    Nat.sub (Nat.add c (Nat.mul (10 * k * l) rowCopies))
      (Nat.add im (Nat.mul k (Nat.add q.x q.y)))⟩

def component (x y : ℕ) : ℕ :=
  let u := Nat.add (Nat.mul (2 ^ 48) x) y
  Nat.sub (Nat.land (Nat.shiftRight u 49) (Nat.mul (2 ^ 79 - 1) rowCopies))
    (Nat.mul (15 * 2 ^ 50) rowCopies)

def batch (a b z : Pair ℕ) : Pair ℕ :=
  let c := batchMul (2 ^ 51) (2 ^ 49) b z
  ⟨component a.x c.x, component a.y c.y⟩

theorem batchMul_eq {k l : ℕ} (hk : k ≤ 2 ^ 51) (hl : l ≤ 2 ^ 51)
    {P Q : ℕ → Pair ℤ} (hp : ∀ i < 128, Box k (P i)) (hq : ∀ i < 128, Box l (Q i)) :
    batchMul k l (packed 128 128 k P) (packed 128 128 l Q) =
      Column.mul 128 128 k l (packed 128 128 k P) (packed 128 128 l Q) := by
  let a (i : ℕ) := code k (P i).x
  let b (i : ℕ) := code k (P i).y
  let c (i : ℕ) := code l (Q i).x
  let d (i : ℕ) := code l (Q i).y
  have ha (i : ℕ) (hi : i < 128) : a i ≤ 2 * k := code_le (hp i hi).1
  have hb (i : ℕ) (hi : i < 128) : b i ≤ 2 * k := code_le (hp i hi).2
  have hc (i : ℕ) (hi : i < 128) : c i ≤ 2 * l := code_le (hq i hi).1
  have hd (i : ℕ) (hi : i < 128) : d i ≤ 2 * l := code_le (hq i hi).2
  have h₁ := product_eq (f := a) (g := c)
    (fun i hi => (ha i hi).trans (by omega)) (fun i hi => (hc i hi).trans (by omega))
  have h₂ := product_eq (f := b) (g := d)
    (fun i hi => (hb i hi).trans (by omega)) (fun i hi => (hd i hi).trans (by omega))
  have h₃ : product (Nat.add (vec B 128 a) (vec B 128 b))
      (Nat.add (vec B 128 c) (vec B 128 d)) =
      times 128 128 (vec B 128 a + vec B 128 b) (vec B 128 c + vec B 128 d) := by
    change product (vec B 128 a + vec B 128 b) (vec B 128 c + vec B 128 d) = _
    rw [add_vec, add_vec]
    exact product_eq
      (fun i hi => (Nat.add_le_add (ha i hi) (hb i hi)).trans (by omega))
      (fun i hi => (Nat.add_le_add (hc i hi) (hd i hi)).trans (by omega))
  change batchMul k l ⟨vec B 128 a, vec B 128 b⟩ ⟨vec B 128 c, vec B 128 d⟩ =
    Column.mul 128 128 k l ⟨vec B 128 a, vec B 128 b⟩ ⟨vec B 128 c, vec B 128 d⟩
  simp only [batchMul, h₁, h₂, h₃]
  rfl

theorem batch_eq {A F Z : ℕ → Pair ℤ}
    (ha : ∀ i < 128, Box (2^51) (A i)) (hf : ∀ i < 128, Box (2^51) (F i))
    (hz : ∀ i < 128, Box (2^49) (Z i))
    (ho : ∀ i < 128, Box (2^51) (child (A i) (F i) (Z i))) :
    batch (packed 128 128 (2^51) A) (packed 128 128 (2^51) F) (packed 128 128 (2^49) Z) =
      packed 128 128 (2^51) (fun i => child (A i) (F i) (Z i)) := by
  rw [← Column.advance_eq (by decide) ha hf hz ho, batch, batchMul_eq le_rfl (by decide) hf hz]
  rfl

theorem magnitude_eq {P : ℕ → Pair ℤ} (hp : ∀ i < 128, Box (2^51) (P i)) :
    magnitude (packed 128 128 (2^51) P) = vec B 128 (fun i => Column.length (P i)) :=
  Column.magnitude_eq hp

end CollatzLocal.Narrow.Twin
end
