module
public import D37MeanBox

/-! Coverage of an affine image by neighboring cells is used twice, once
for the stationary profile and once for the count-dependent multiplier. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

variable {m i k n a b l r d z : ℕ} {x f : ℕ → ℕ}

theorem linear_bound {m A B p q x y v : ℕ}
    (hs : p+q ≤ W) (ht : W*m ≤ 2^24*(A+B))
    (hp : p*m ≤ 2^24*A) (hq : q*m ≤ 2^24*B)
    (hv : v ≤ linear p q x y / 2^24) :
    m*v ≤ A*x+B*y := by
  let t := min x y
  have hx : t ≤ x := min_le_left .. 
  have hy : t ≤ y := min_le_right ..
  have he : p+q+(W-p-q) = W := by omega
  have ha : linear p q x y = W*t + p*(x-t) + q*(y-t) := by
    have a := Nat.sub_add_cancel hx
    have b := Nat.sub_add_cancel hy
    change p*x+q*y+(W-p-q)*t = _
    linarith only [congrArg (· * t) he,congrArg (p * ·) a,congrArg (q * ·) b]
  have hu := (Nat.mul_le_mul_right (2^24) hv).trans (Nat.div_mul_le_self _ _)
  rw [ha] at hu
  have h1 := Nat.mul_le_mul_right t ht
  have h2 := Nat.mul_le_mul_right (x-t) hp
  have h3 := Nat.mul_le_mul_right (y-t) hq
  have h4 := Nat.mul_le_mul_left m hu
  have h5 := congrArg (A * ·) (Nat.sub_add_cancel hx)
  have h6 := congrArg (B * ·) (Nat.sub_add_cancel hy)
  linarith only [h1,h2,h3,h4,h5,h6]

def touches (x : ℕ → ℕ) (n d z l r k : ℕ) : Prop :=
  (k<n ∧ d*x k+z < r ∧ l < d*x (k+1)+z) ∨
  (k=n ∧ (l < z ∨ d*x n+z < r))

theorem sorted (h : ∀ i<n, x i < x (i+1)) (hk : k ≤ i) (hi : i ≤ n) :
    x k ≤ x i := by
  induction i, hk using Nat.le_induction with
  | base => rfl
  | succ i _ ih => exact (ih (by omega)).trans (h i hi).le

theorem get4 (h : ∀ i<n, x i < x (i+1)) (hf : f n = 0)
    (hb : b ≤ 3) (hc : hit x n a b d z l r) (hk : touches x n d z l r k) :
    min4 f a b ≤ f k := by
  rcases hc with rfl|⟨hi,hl,hr⟩
  · exact (min4_le hb le_rfl (Nat.le_add_right ..)).trans (hf.le.trans (Nat.zero_le _))
  rcases hk with ⟨hk,hs,ht⟩ | ⟨_,ht|ht⟩
  · refine min4_le hb ?_ ?_
    · by_contra! hx
      have := Nat.mul_le_mul_left d (sorted h (show k+1≤a from hx) (by omega : a≤n))
      omega
    by_contra! hx
    have := Nat.mul_le_mul_left d (sorted h (show a+b+1≤k from hx) hk.le)
    omega
  · omega
  have := Nat.mul_le_mul_left d (sorted h (show a+b+1≤n from hi) le_rfl)
  omega

def pos (f : ℕ → ℕ) (i : ℕ) := point (f i)
def ht (f : ℕ → ℕ) (i : ℕ) := weight (f i)
def partOf (f : ℕ → ℕ) (i : ℕ) := if i<N then part (f i) else M

theorem x_lt (h : Stationary f) (i : ℕ) (hi : i < N) : pos f i < pos f (i+1) :=
  (h.checked i hi).1
theorem y_lt (c : ℕ) (hc : c < M) : y c < y (c+1) := (grid_ok hc).1

theorem inside (h : Stationary f) (hi : i<N) :
    partOf f i < M ∧ y (partOf f i) ≤ pos f i ∧ pos f (i+1) ≤ y (partOf f i+1) := by
  obtain ⟨_,_,hp,hl,hr,_⟩ := h.checked i hi
  rw [partOf,ite_eq_left hi]
  exact ⟨hp,hl,hr⟩

theorem coarsen (h : Stationary f) (hi : i<N)
    (hk : touches (pos f) N d z (2*pos f i) (2*pos f (i+1)) k) :
    touches y M d z (2*y (partOf f i)) (2*y (partOf f i+1)) (partOf f k) := by
  obtain ⟨_,ha,hb⟩ := inside h hi
  rcases hk with ⟨hk,hu,hv⟩ | ⟨rfl,hx⟩
  · obtain ⟨hc,hd,he⟩ := inside h hk
    exact Or.inl ⟨hc,by have := Nat.mul_le_mul_left d hd;omega,
      by have := Nat.mul_le_mul_left d he;omega⟩
  have hh : pos f N = y M := by rw [pos,h.stop];decide +kernel
  rw [hh] at hx
  exact Or.inr ⟨by simp [partOf],by omega⟩

#print axioms linear_bound
#print axioms get4
#print axioms coarsen
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
