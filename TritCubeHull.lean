module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An outer polygon for the two coordinates x², y² with x³ + y³ ≤ 2.
The tangents at knots 0, .22, .56, .85 and 1 use coefficients rounded
down at scale 10^12. Each of the four positive-side edges is checked
at both endpoints by integer arithmetic. -/
@[expose] public section
namespace CollatzLocal.TritCube

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def hullPrice (z : Nat) : Nat :=
  if z = 0 then 1074005916905 else
  if z = 1 then 925994083095 else
  if z = 2 then 1254905917392 else
  if z = 3 then 716006485948 else
  if z = 4 then 1444266736523 else
  if z = 5 then 427261735301 else
  if z = 6 then 1587401051970 else
  96559405085

def hullFlip (z : Nat) : Nat := if z%2=0 then z+1 else z-1

private theorem young (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    3 * a * x^2 ≤ a^3 + 2*x^3 := by
  have h := mul_nonneg (sq_nonneg (a-x)) (add_nonneg ha (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx))
  linarith only [h]

/-- The rounded-down pair still gives an upper bound on the whole arc. -/
private theorem tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : x^3+y^3 ≤ 2)
    (a b : ℕ) (hab : a^3 + b^3 ≤ 2 * 10^36) :
    (a:ℝ) * (10^12*x^2) + (b:ℝ) * (10^12*y^2) ≤ 2*10^24 := by
  have ht : (a:ℝ)^3 + (b:ℝ)^3 ≤ 2*10^36 := by exact_mod_cast hab
  have hp := young a (10^12*x) (by positivity) (by positivity)
  have hq := young b (10^12*y) (by positivity) (by positivity)
  linarith only [ht,hp,hq,hc]

private def point (i : Fin 8) : ℝ := (hullPrice i.val : ℝ)

private def reflect (i : Fin 8) : Fin 8 :=
  ⟨hullFlip i.val, (by decide +kernel : ∀ j : Fin 8, hullFlip j.val < 8) i⟩

private theorem reflect_twice : ∀ i : Fin 8, reflect (reflect i) = i := by decide +kernel

private def Majorant (X Y : ℝ) : Prop :=
  ∃ (i j : Fin 8) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
    X ≤ (1-t)*point i + t*point j ∧
    Y ≤ (1-t)*point (reflect i) + t*point (reflect j)

private theorem Majorant.symm {X Y : ℝ} (he : Majorant X Y) : Majorant Y X := by
  obtain ⟨i,j,t,h0,h1,hx,hy⟩ := he
  exact ⟨reflect i,reflect j,t,h0,h1,hy,by simpa only [reflect_twice] using hx⟩

private theorem segment {X Y : ℝ} (i j : Fin 8) (a b : ℕ)
    (hl : point i ≤ X) (hr : X ≤ point j)
    (ht : (a:ℝ)*X + (b:ℝ)*Y ≤ 2*10^24)
    (chk : hullPrice i.val < hullPrice j.val ∧ 0 < b ∧
      2*10^24 ≤ a*hullPrice i.val + b*hullPrice (reflect i).val ∧
      2*10^24 ≤ a*hullPrice j.val + b*hullPrice (reflect j).val) :
    Majorant X Y := by
  have hlt : point i < point j := by unfold point; exact_mod_cast chk.1
  have hpos : (0:ℝ) < b := by exact_mod_cast chk.2.1
  have hi : 2*10^24 ≤ (a:ℝ)*point i + (b:ℝ)*point (reflect i) := by
    unfold point
    exact_mod_cast chk.2.2.1
  have hj : 2*10^24 ≤ (a:ℝ)*point j + (b:ℝ)*point (reflect j) := by
    unfold point
    exact_mod_cast chk.2.2.2
  have hd := sub_pos.mpr hlt
  let t := (X-point i)/(point j-point i)
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hd.le
  have h1 : t ≤ 1 := (div_le_iff₀ hd).mpr (by rw [one_mul]; linarith only [hr])
  have he : X = (1-t)*point i + t*point j := by
    have h : t * (point j - point i) = X - point i := div_mul_cancel₀ _ hd.ne'
    linarith only [h]
  refine ⟨i,j,t,h0,h1,he.le,?_⟩
  have hb := add_le_add (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h1))
    (mul_le_mul_of_nonneg_left hj h0)
  apply le_of_mul_le_mul_left _ hpos
  linarith only [ht,hb,congrArg (fun v : ℝ => (a:ℝ)*v) he]

private theorem ordered (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : x^3+y^3 ≤ 2) (ho : y ≤ x) : Majorant (10^12*x^2) (10^12*y^2) := by
  rcases le_total (10^12*x^2) (point 1) with r | l
  · have hs : 10^12*y^2 ≤ 10^12*x^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy ho _) (by positivity)
    have hp : point 1 ≤ point 0 := by
      unfold point
      exact_mod_cast (by decide +kernel : hullPrice (1 : Fin 8).val ≤ hullPrice (0 : Fin 8).val)
    refine ⟨0,0,0,le_rfl,zero_le_one,?_,?_⟩
    · simpa using r.trans hp
    · rw [show reflect 0 = 1 by decide +kernel, sub_zero, one_mul, zero_mul, add_zero]
      exact hs.trans r
  rcases le_total (10^12*x^2) (point 0) with r | l'
  · exact segment 1 0 1000000000000 1000000000000 l r
      (tangent x y hx hy hc _ _ (by decide +kernel)) (by decide +kernel)
  rcases le_total (10^12*x^2) (point 2) with r | l
  · exact segment 0 2 1068529730148 920516408251 l' r
      (tangent x y hx hy hc _ _ (by decide +kernel)) (by decide +kernel)
  rcases le_total (10^12*x^2) (point 4) with r | l'
  · exact segment 2 4 1159777999529 760590492152 l r
      (tangent x y hx hy hc _ _ (by decide +kernel)) (by decide +kernel)
  have hend : 10^12*x^2 ≤ point 6 := by
    have h := tangent x y hx hy hc 1259921049894 0 (by decide +kernel)
    have hi : point 6 = 1587401051970 := by
      unfold point
      exact_mod_cast (by decide +kernel : hullPrice (6 : Fin 8).val = 1587401051970)
    norm_num at h
    linarith only [h,hi]
  exact segment 4 6 1227601026192 531329284591 l' hend
    (tangent x y hx hy hc _ _ (by decide +kernel)) (by decide +kernel)

/-- The same two nonnegative weights dominate both coordinates. -/
theorem hull_table (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : x^3+y^3 ≤ 2) :
    ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      10^12*x^2 ≤ ∑ i, w i * (hullPrice i.val : ℝ) ∧
      10^12*y^2 ≤ ∑ i, w i * (hullPrice (hullFlip i.val) : ℝ) := by
  have hm : Majorant (10^12*x^2) (10^12*y^2) := by
    rcases le_total y x with h|h
    · exact ordered x y hx hy hc h
    exact (ordered y x hy hx ((add_comm ..).trans_le hc) h).symm
  obtain ⟨i,j,t,h0,h1,hp,hq⟩ := hm
  let w (u : Fin 8) := (if i = u then 1-t else 0) + (if j = u then t else 0)
  have test (f : Fin 8 → ℝ) : (∑ u, w u * f u) = (1-t)*f i + t*f j := by
    simp [w,add_mul,ite_mul,Finset.sum_add_distrib]
  refine ⟨w,?_,?_,?_,?_⟩
  · intro u
    unfold w
    apply add_nonneg
    · split
      · exact sub_nonneg.mpr h1
      · exact le_rfl
    · split
      · exact h0
      · exact le_rfl
  · simpa using test (fun _ => 1)
  · exact hp.trans_eq (test point).symm
  · exact hq.trans_eq (test (fun u => point (reflect u))).symm

theorem hull (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : x^3+y^3 ≤ 2) :
    ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      10^12*x^2 ≤ ∑ i, w i * (hullPrice i.val : ℝ) ∧
      10^12*y^2 ≤ ∑ i, w i * (hullPrice (i.val ^^^ 1) : ℝ) := by
  have hf : ∀ i : Fin 8, i.val ^^^ 1 = hullFlip i.val := by decide +kernel
  simp only [hf]
  exact hull_table x y hx hy hc

#print axioms hull_table
#print axioms hull
end CollatzLocal.TritCube
end
