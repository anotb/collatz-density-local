module

public import Level.Count.Arc.ArcProduct
public import Level.Count.Arc.ArcVector

/-!
# Vectorized radial bounds after four and five reflections

All intermediate coordinates fit into the lower 127 bits of each
128-bit slot, even with a starting coordinate as large as 2^51.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Column
open Diagonal Radial

abbrev B : ℕ := 2^128

def fields (n : ℕ) (v : ℕ → ℕ × ℕ) : Pair ℕ :=
  ⟨vec B n (fun i => (v i).1),vec B n (fun i => (v i).2)⟩

def Range (n L : ℕ) (v : ℕ → ℕ × ℕ) : Prop :=
  ∀ i < n, (v i).1 ≤ L ∧ (v i).2 ≤ L

def reflect (n a b : ℕ) (p : Pair ℕ) : Pair ℕ :=
  let r := a * p.y
  let s := b * p.x
  ⟨a*p.x + b*p.y, 2 * maximum 128 n r s - (r+s)⟩

def foldRow (n : ℕ) (p : Pair ℕ) : Pair ℕ :=
  reflect n 6399 160 (reflect n 1599 80 (reflect n 399 40
    (reflect n 99 20 (reflect n 12 5 p))))

def project (n : ℕ) (p : Pair ℕ) : ℕ :=
  let v := foldRow n p
  drop 128 n 75 (1094182 * (6399*v.x + 80*v.y)) + copies B n

variable {n L : ℕ} {v : ℕ → ℕ × ℕ}

theorem Range.rotate (h : Range n L v) (a b : ℕ) :
    Range n ((a+b)*L) (fun i => Radial.rotate a b (v i)) := by
  intro i hi
  have hl := Nat.mul_le_mul_left a (h i hi).1
  have hr := Nat.mul_le_mul_left b (h i hi).2
  have hl' := Nat.mul_le_mul_left a (h i hi).2
  have hr' := Nat.mul_le_mul_left b (h i hi).1
  simp only [Radial.rotate, Radial.dist, Nat.add_mul]
  omega

theorem dist_eq (x y : ℕ) : 2 * max x y = x + y + Radial.dist x y := by
  unfold Radial.dist
  omega

private theorem remove_vec {b : ℕ} {f g r : ℕ → ℕ}
    (h : ∀ i < n, f i = g i + r i) : vec b n f - vec b n g = vec b n r := by
  rw [vec_congr h, ← add_vec, Nat.add_sub_cancel_left]

theorem reflect_eq {a b : ℕ} (h : Range n L v) (hs : (a+b)*L < 2^127) :
    reflect n a b (fields n v) = fields n (fun i => rotate a b (v i)) := by
  have h₀ : Radix (2^127) n (fun i => a*(v i).2) := by
    intro i hi
    exact (Nat.mul_le_mul (Nat.le_add_right a b) (h i hi).2).trans_lt hs
  have h₁ : Radix (2^127) n (fun i => b*(v i).1) := by
    intro i hi
    exact (Nat.mul_le_mul (Nat.le_add_left b a) (h i hi).1).trans_lt hs
  simp only [reflect, fields, scale, add_vec, rotate]
  rw [maximum_eq h₀ h₁,scale]
  congr 1
  exact remove_vec fun _ _ => dist_eq _ _

theorem foldRow_eq (h : Range n (2^51) v) :
    foldRow n (fields n v) = fields n (fun i => final (v i)) := by
  have h₁ := h.rotate 12 5
  have h₂ := h₁.rotate 99 20
  have h₃ := h₂.rotate 399 40
  have h₄ := h₃.rotate 1599 80
  rw [foldRow, reflect_eq h (by decide +kernel), reflect_eq h₁ (by decide +kernel),
    reflect_eq h₂ (by decide +kernel), reflect_eq h₃ (by decide +kernel),
    reflect_eq h₄ (by decide +kernel)]
  rfl

theorem project_eq (h : Range n (2^51) v) :
    project n (fields n v) = vec B n (fun i => radius (v i).1 (v i).2) := by
  have cap : 1094182 * ((6399+80) * (9780222386417 * 2^51)) < B := by decide +kernel
  have hv : Range n (9780222386417 * 2^51) (fun i => final (v i)) :=
    ((((h.rotate 12 5).rotate 99 20).rotate 399 40).rotate 1599 80).rotate 6399 160
  have hf : Radix B n (fun i => 1094182 * (6399*(final (v i)).1 + 80*(final (v i)).2)) := by
    intro i hi
    rw [Nat.add_mul] at cap
    exact (Nat.mul_le_mul_left 1094182 (Nat.add_le_add
      (Nat.mul_le_mul_left 6399 (hv i hi).1)
      (Nat.mul_le_mul_left 80 (hv i hi).2))).trans_lt cap
  have ho := copies_eq (by decide +kernel : 1 < B) n 1
  rw [one_mul] at ho
  rw [project, foldRow_eq h]
  simp only [fields, scale, add_vec]
  rw [drop_eq (by decide : 0 < 128) (by decide : 75 ≤ 128) hf,ho,add_vec]
  exact vec_congr fun i _ => by simp only [radius, Nat.shiftRight_eq_div_pow]

def absolute (n x : ℕ) : ℕ :=
  let c := 2^51 * copies B n
  2 * maximum 128 n x c - (x+c)

theorem absolute_eq {f : ℕ → ℤ} (hf : ∀ i < n, |f i| ≤ (2^51 : ℕ)) :
    absolute n (vec B n (fun i => code (2^51) (f i))) =
      vec B n (fun i => (f i).natAbs) := by
  have h : Radix (2^127) n (fun i => code (2^51) (f i)) :=
    fun i hi => (code_le (hf i hi)).trans_lt (by decide +kernel)
  have hc : Radix (2^127) n (fun _ => 2^51) := fun _ _ => (by decide +kernel : (2:ℕ)^51 < 2^127)
  simp only [absolute, copies_eq (by decide +kernel : 1 < B), maximum_eq h hc,
    scale, add_vec]
  refine remove_vec fun i hi => ?_
  have he := code_cast (hf i hi)
  omega

def sort (n : ℕ) (p : Pair ℕ) : Pair ℕ :=
  let x := absolute n p.x
  let y := absolute n p.y
  let z := maximum 128 n x y
  ⟨z,x+y-z⟩

def ordered (p : Pair ℤ) : ℕ × ℕ :=
  (max p.x.natAbs p.y.natAbs, min p.x.natAbs p.y.natAbs)

theorem ordered_range {P : ℕ → Pair ℤ} (hp : ∀ i < n, Box (2^51) (P i)) :
    Range n (2^51) (fun i => ordered (P i)) := by
  intro i hi
  obtain ⟨hx,hy⟩ := hp i hi
  have ha : (P i).x.natAbs ≤ 2^51 := Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])
  have hb : (P i).y.natAbs ≤ 2^51 := Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])
  simp only [ordered]
  omega

theorem sort_eq {P : ℕ → Pair ℤ} (hp : ∀ i < n, Box (2^51) (P i)) :
    sort n (packed 128 n (2^51) P) = fields n (fun i => ordered (P i)) := by
  have hx (i : ℕ) (hi : i < n) : |(P i).x| ≤ (2^51 : ℕ) := (hp i hi).1
  have hy (i : ℕ) (hi : i < n) : |(P i).y| ≤ (2^51 : ℕ) := (hp i hi).2
  have hf : Radix (2^127) n (fun i => (P i).x.natAbs) := by
    intro i hi
    have h := hx i hi
    have ha : (P i).x.natAbs ≤ 2^51 := Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])
    exact ha.trans_lt (by decide +kernel)
  have hg : Radix (2^127) n (fun i => (P i).y.natAbs) := by
    intro i hi
    have h := hy i hi
    have ha : (P i).y.natAbs ≤ 2^51 := Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])
    exact ha.trans_lt (by decide +kernel)
  simp only [sort, packed, absolute_eq (f := fun i => (P i).x) hx,
    absolute_eq (f := fun i => (P i).y) hy, maximum_eq hf hg, ordered, fields, add_vec]
  congr 1
  refine remove_vec fun i hi => ?_
  omega

def magnitude (n : ℕ) (p : Pair ℕ) : ℕ := project n (sort n p)

def length (p : Pair ℤ) : ℕ := radius (ordered p).1 (ordered p).2

theorem magnitude_eq {P : ℕ → Pair ℤ} (hp : ∀ i < n, Box (2^51) (P i)) :
    magnitude n (packed 128 n (2^51) P) = vec B n (fun i => length (P i)) := by
  rw [magnitude, sort_eq hp]
  exact project_eq (ordered_range hp)

theorem length_valid (p : Pair ℤ) : ArcInteger.Valid ⟨p.x,p.y,length p⟩ :=
  radius_bound.inside p.x p.y

end CollatzLocal.Narrow.Column
end

/-!
# Simultaneous rounded updates

Each component has its own integer offset. After the planar product,
a division by 2 R on the weighted sum of both parents and removal of
the excess offset gives the new coefficient. The discarded remainders
satisfy the integer residual test.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Column
open Diagonal ArcInteger

def roundedComponent (a c : ℤ) : ℤ := (2^48 * a + c) / 2^49

def child (a b z : Pair ℤ) : Pair ℤ :=
  let c := multiply b z
  ⟨roundedComponent a.x c.x, roundedComponent a.y c.y⟩

def vectorComponent (n x y : ℕ) : ℕ :=
  drop 128 n 49 (2^48 * x + y) - (15 * 2^50) * copies (2^128) n

def advance (n : ℕ) (a b z : Pair ℕ) : Pair ℕ :=
  let c := mul 128 n (2^51) (2^49) b z
  ⟨vectorComponent n a.x c.x,vectorComponent n a.y c.y⟩

private theorem rounding_code {a c : ℤ} (ha : |a| ≤ (2^51 : ℕ))
    (hc : |c| ≤ (8 * 2^51 * 2^49 : ℕ))
    (ho : |roundedComponent a c| ≤ (2^51 : ℕ)) :
    (2^48 * code (2^51) a + code (8*2^51*2^49) c) / 2^49 =
      15 * 2^50 + code (2^51) (roundedComponent a c) := by
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_ediv, Nat.cast_add, Nat.cast_mul]
  rw [code_cast ha, code_cast hc, code_cast ho]
  push_cast
  unfold roundedComponent
  omega

private theorem vectorComponent_eq {n : ℕ} {f g : ℕ → ℤ}
    (hf : ∀ i < n, |f i| ≤ (2^51 : ℕ))
    (hg : ∀ i < n, |g i| ≤ (8*2^51*2^49 : ℕ))
    (ho : ∀ i < n, |roundedComponent (f i) (g i)| ≤ (2^51 : ℕ)) :
    vectorComponent n (vec (2^128) n (fun i => code (2^51) (f i)))
      (vec (2^128) n (fun i => code (8*2^51*2^49) (g i))) =
      vec (2^128) n (fun i => code (2^51) (roundedComponent (f i) (g i))) := by
  have hr : Radix (2^128) n
      (fun i => 2^48 * code (2^51) (f i) + code (8*2^51*2^49) (g i)) :=
    fun i hi => (Nat.add_le_add (Nat.mul_le_mul_left (2^48) (code_le (hf i hi)))
      (code_le (hg i hi))).trans_lt (by decide +kernel)
  rw [vectorComponent, scale, add_vec, drop_eq (by decide : 0 < 128)
    (by decide : 49 ≤ 128) hr, copies_eq (by decide +kernel : 1 < (2:ℕ)^128)]
  have he := vec_congr (n := n) (b := 2^128)
    (f := fun i => (2^48 * code (2^51) (f i) + code (8*2^51*2^49) (g i)) / 2^49)
    (g := fun i => 15 * 2^50 + code (2^51) (roundedComponent (f i) (g i)))
    (fun i hi => rounding_code (hf i hi) (hg i hi) (ho i hi))
  rw [he, ← add_vec, Nat.add_sub_cancel_left]

theorem advance_eq {n : ℕ} (hn : 0 < n) {A F Z : ℕ → Pair ℤ}
    (ha : ∀ i < n, Box (2^51) (A i)) (hf : ∀ i < n, Box (2^51) (F i))
    (hz : ∀ i < n, Box (2^49) (Z i))
    (ho : ∀ i < n, Box (2^51) (child (A i) (F i) (Z i))) :
    advance n (packed 128 n (2^51) A) (packed 128 n (2^51) F) (packed 128 n (2^49) Z) =
      packed 128 n (2^51) (fun i => child (A i) (F i) (Z i)) := by
  have h := mul_eq (by decide +kernel : 0 < 2^51)
    (by decide +kernel : 16 * 2^51 * 2^49 < 2^128) (by decide) hn hf hz
  simp only [advance,h]
  simp only [packed,child]
  congr 1
  · exact vectorComponent_eq (f := fun i => (A i).x) (g := fun i => (multiply (F i) (Z i)).x)
      (fun i hi => (ha i hi).1) (fun i hi => ((hf i hi).mul (hz i hi)).1)
      (fun i hi => (ho i hi).1)
  · exact vectorComponent_eq (f := fun i => (A i).y) (g := fun i => (multiply (F i) (Z i)).y)
      (fun i hi => (ha i hi).2) (fun i hi => ((hf i hi).mul (hz i hi)).2)
      (fun i hi => (ho i hi).2)

def asPoint (p : Pair ℤ) (b : ℕ) : Five.Baby.Point := ⟨p.x,p.y,b⟩

theorem child_near (a b z : Pair ℤ) (r s t u : ℕ) :
    Near R48 (asPoint a r) (asPoint b s) (asPoint z t) (asPoint (child a b z) u)
      (4*R48) := by
  have he (x y : ℤ) :
      (2^48*x + y - 2*2^48*roundedComponent x y)^2 ≤ (2:ℤ)^98 := by
    have hf : 2^48*x + y - 2*2^48*roundedComponent x y =
        (2^48*x+y) % 2^49 := by
      rw [roundedComponent, show (2:ℤ)*2^48 = 2^49 by norm_num, mul_comm (2^49 : ℤ)]
      exact sub_eq_of_eq_add (Int.emod_add_ediv_mul _ _).symm
    rw [hf, show (2:ℤ)^98 = (2^49)^2 by norm_num]
    exact pow_le_pow_left₀ (Int.emod_nonneg _ (by norm_num))
      (Int.emod_lt_of_pos _ (by norm_num)).le _
  simp only [Near, asPoint, child, multiply, Five.Baby.Inside, R48, Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_mul,← sq]
  linarith only [he a.x (b.x*z.x-b.y*z.y), he a.y (b.x*z.y+b.y*z.x)]

end CollatzLocal.Narrow.Column
end

/-!
# The price of an entire row in one scalar product

Store the weights in reverse order. If every convolution coefficient
fits a digit, the middle digit of the product gives the exact charge.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Diagonal
open Finset

variable {b n i : ℕ} {f g : ℕ → ℕ}

def offset (n i : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  if i ≤ j ∧ j < i+n then f (j-i) else 0

theorem vec_offset (hi : i ≤ n) (b : ℕ) (f : ℕ → ℕ) :
    vec b (2*n) (offset n i f) = b^i * vec b n f := by
  have hl : ∑ j ∈ range i, b^j * offset n i f j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [offset, ite_eq_right (fun h => (not_le.mpr (mem_range.mp hj)) h.1), mul_zero]
  have hr : ∑ j ∈ range (n-i), b^(i+n+j) * offset n i f (i+n+j) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [offset, ite_eq_right (by omega), mul_zero]
  rw [vec, show 2*n = (i+n)+(n-i) by omega, sum_range_add, hr, add_zero,
    sum_range_add, hl, zero_add, vec, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [offset, ite_eq_left (by omega), Nat.add_sub_cancel_left, pow_add, mul_assoc]

def conv (n : ℕ) (f g : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ range n, offset n i (fun k => f i * g k) j

theorem vec_product (b n : ℕ) (f g : ℕ → ℕ) :
    vec b n f * vec b n g = vec b (2*n) (conv n f g) := by
  have he : vec b n f * vec b n g =
      ∑ i ∈ range n, vec b (2*n) (offset n i (fun k => f i * g k)) := by
    rw [vec, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [vec_offset (mem_range.mp hi).le, mul_assoc, scale]
  rw [he]
  simp only [vec, conv, mul_sum]
  rw [sum_comm]

def reverse (n : ℕ) (g : ℕ → ℕ) (i : ℕ) : ℕ := g (n-1-i)

def dot (b n x y : ℕ) : ℕ := atDigit b (x*y) (n-1)

theorem dot_eq {K : ℕ} (hn : 0 < n) (h : ∀ i < n, ∀ j < n, f i * g j ≤ K)
    (hk : n*K < b) :
    dot b n (vec b n f) (vec b n (reverse n g)) = ∑ i ∈ range n, f i * g i := by
  have hc : Radix b (2*n) (conv n f (reverse n g)) := by
    intro j _
    refine lt_of_le_of_lt (b := ∑ _i ∈ range n, K) (sum_le_sum fun i hi => ?_) ?_
    · rw [offset]
      split
      next =>
        rw [reverse]
        exact h i (mem_range.mp hi) _ (by omega)
      next => exact Nat.zero_le _
    · simpa using hk
  rw [dot, vec_product, hc.get (by omega)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [offset, ite_eq_left (by omega), reverse, Nat.sub_sub_self (by omega : i ≤ n-1)]

theorem add_prefix (b n m : ℕ) (f : ℕ → ℕ) :
    vec b (n+m) f = vec b n f + b^n * vec b m (fun j => f (n+j)) := by
  rw [vec, vec, vec, sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add, mul_assoc]

theorem take_eq (h : Radix b n f) (hi : i ≤ n) : vec b n f % b^i = vec b i f := by
  have hf : Radix b i f := fun j hj => h j (hj.trans_le hi)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_prefix, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf.lt]

theorem pad_eq (hi : i ≤ n) (b : ℕ) (f : ℕ → ℕ) :
    vec b i f = vec b n (fun j => if j < i then f j else 0) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_prefix]
  have he : vec b k (fun j => if i+j < i then f (i+j) else 0) = 0 := by
    simp [vec]
  rw [he, mul_zero, add_zero]
  exact vec_congr fun _ hj => (ite_eq_left hj).symm

def clip (b lo hi x : ℕ) : ℕ := (x % b^hi) - (x % b^lo)

theorem clip_eq {lo hi : ℕ} (hf : Radix b n f) (hl : lo ≤ hi) (hh : hi ≤ n) :
    clip b lo hi (vec b n f) = vec b n (fun j => if lo ≤ j ∧ j < hi then f j else 0) := by
  rw [clip, take_eq hf hh, take_eq hf (hl.trans hh), pad_eq hh, pad_eq (hl.trans hh),
    sub_vec]
  · refine vec_congr fun j _ => ?_
    split_ifs <;> omega
  intro j _
  change (if j < lo then f j else 0) ≤ (if j < hi then f j else 0)
  split_ifs <;> omega

end CollatzLocal.Narrow.Diagonal
end
