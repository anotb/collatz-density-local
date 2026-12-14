module

public import Level.Count.Arc.ArcMovement

/-!
# Separating the outer product into short blocks

Splitting the vector before the diagonal extraction reduces the number
of unused products in the kernel. Joining consecutive blocks preserves
the exact digitwise product.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Diagonal
open Column

def blocked (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,x,y => times 128 m x y
  | d+1,x,y =>
    let h := B^(2^d*m)
    blocked m d (x%h) (y%h) + h * blocked m d (x/h) (y/h)

variable {m n : ℕ} {f g : ℕ → ℕ}

theorem half_mod (hf : Radix B (n+n) f) :
    vec B (n+n) f % B^n = vec B n f := take_eq hf (by omega)

theorem half_div (hf : Radix B (n+n) f) :
    vec B (n+n) f / B^n = vec B n (fun i => f (n+i)) := by
  have hh : Radix B n f := fun i hi => hf i (by omega)
  rw [add_prefix, Nat.add_mul_div_left _ _ (by positivity : 0 < B^n),
    Nat.div_eq_of_lt hh.lt, Nat.zero_add]

theorem blocked_eq (hm : 0 < m) (d : ℕ) (hf : Radix B (2^d*m) f)
    (hg : Radix B (2^d*m) g) (hc : ∀ i < 2^d*m, ∀ j < 2^d*m, f i * g j < B) :
    blocked m d (vec B (2^d*m) f) (vec B (2^d*m) g) =
      vec B (2^d*m) (fun i => f i * g i) := by
  induction d generalizing f g with
  | zero =>
    simp only [blocked, pow_zero, one_mul] at *
    exact times_eq (by decide) hm hg hc
  | succ d ih =>
    have he : 2^(d+1)*m = 2^d*m + 2^d*m := by ring
    rw [he] at hf hg hc ⊢
    rw [blocked, half_mod hf, half_mod hg, half_div hf, half_div hg]
    have ha := ih (f := f) (g := g) (fun i hi => hf i (by omega))
      (fun i hi => hg i (by omega)) (fun i hi j hj => hc i (by omega) j (by omega))
    have hb := ih (f := fun i => f (2^d*m+i)) (g := fun i => g (2^d*m+i))
      (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))
      (fun i hi j hj => hc _ (by omega) _ (by omega))
    rw [ha,hb,add_prefix]

def product64 (x y : ℕ) : ℕ := blocked 16 2 x y

theorem product64_eq (hf : ∀ i < 64, f i ≤ 2^54) (hg : ∀ i < 64, g i ≤ 2^54) :
    product64 (vec B 64 f) (vec B 64 g) =
      times 128 64 (vec B 64 f) (vec B 64 g) := by
  have h₀ : Radix B 64 f := fun i hi => (hf i hi).trans_lt (by decide +kernel)
  have h₁ : Radix B 64 g := fun i hi => (hg i hi).trans_lt (by decide +kernel)
  have h₂ : ∀ i < 64, ∀ j < 64, f i * g j < B :=
    fun i hi j hj => (Nat.mul_le_mul (hf i hi) (hg j hj)).trans_lt (by decide +kernel)
  rw [times_eq (by decide : 0 < 128) (by decide) h₁ h₂]
  exact blocked_eq (m := 16) (by decide) 2 h₀ h₁ h₂

end CollatzLocal.Narrow.Diagonal
end

/-! ## Three simultaneous real products -/

@[expose] public section
namespace CollatzLocal.Narrow.Column
open Diagonal

def batchMul (k l : ℕ) (p q : Pair ℕ) : Pair ℕ :=
  let a := product64 p.x q.x
  let b := product64 p.y q.y
  let c := product64 (p.x+p.y) (q.x+q.y)
  let ones := copies B 64
  ⟨(a + l*p.y + k*q.y + 8*k*l*ones) - (b + l*p.x + k*q.x),
   (c + 10*k*l*ones) - (a+b + l*(p.x+p.y) + k*(q.x+q.y))⟩

theorem batchMul_eq {k l : ℕ} (hk : k ≤ 2^51) (hl : l ≤ 2^51)
    {P Q : ℕ → Pair ℤ} (hp : ∀ i < 64, Box k (P i)) (hq : ∀ i < 64, Box l (Q i)) :
    batchMul k l (packed 128 64 k P) (packed 128 64 l Q) =
      mul 128 64 k l (packed 128 64 k P) (packed 128 64 l Q) := by
  let a (i : ℕ) := code k (P i).x
  let b (i : ℕ) := code k (P i).y
  let c (i : ℕ) := code l (Q i).x
  let d (i : ℕ) := code l (Q i).y
  have ha (i : ℕ) (hi : i < 64) : a i ≤ 2*k := code_le (hp i hi).1
  have hb (i : ℕ) (hi : i < 64) : b i ≤ 2*k := code_le (hp i hi).2
  have hc (i : ℕ) (hi : i < 64) : c i ≤ 2*l := code_le (hq i hi).1
  have hd (i : ℕ) (hi : i < 64) : d i ≤ 2*l := code_le (hq i hi).2
  have h₁ := product64_eq (f := a) (g := c)
    (fun i hi => (ha i hi).trans (by omega)) (fun i hi => (hc i hi).trans (by omega))
  have h₂ := product64_eq (f := b) (g := d)
    (fun i hi => (hb i hi).trans (by omega)) (fun i hi => (hd i hi).trans (by omega))
  have h₃ := product64_eq (f := fun i => a i + b i) (g := fun i => c i + d i)
    (fun i hi => (Nat.add_le_add (ha i hi) (hb i hi)).trans (by omega))
    (fun i hi => (Nat.add_le_add (hc i hi) (hd i hi)).trans (by omega))
  change batchMul k l ⟨vec B 64 a,vec B 64 b⟩ ⟨vec B 64 c,vec B 64 d⟩ =
    mul 128 64 k l ⟨vec B 64 a,vec B 64 b⟩ ⟨vec B 64 c,vec B 64 d⟩
  simp only [batchMul, mul,add_vec,h₁,h₂,h₃,B]

def batch (a b z : Pair ℕ) : Pair ℕ :=
  let c := batchMul (2^51) (2^49) b z
  ⟨vectorComponent 64 a.x c.x,vectorComponent 64 a.y c.y⟩

theorem batch_eq {A F Z : ℕ → Pair ℤ}
    (ha : ∀ i < 64, Box (2^51) (A i)) (hf : ∀ i < 64, Box (2^51) (F i))
    (hz : ∀ i < 64, Box (2^49) (Z i))
    (ho : ∀ i < 64, Box (2^51) (child (A i) (F i) (Z i))) :
    batch (packed 128 64 (2^51) A) (packed 128 64 (2^51) F) (packed 128 64 (2^49) Z) =
      packed 128 64 (2^51) (fun i => child (A i) (F i) (Z i)) := by
  rw [← advance_eq (by decide) ha hf hz ho, batch, batchMul_eq le_rfl (by decide) hf hz]
  rfl

end CollatzLocal.Narrow.Column
end
