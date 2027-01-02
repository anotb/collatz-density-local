module
public import D37StageShiftRaw
public import D37FrugalDivide
public import D37PredictJetProof
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Lanes are ordered by an inverse power of two. Doubling the input
    therefore costs a rotation, even for rows whose low digits carry. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Jet.High
open Batch PredictJet ShiftBatch Frugal Finset

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1500000

variable {n m k : ℕ} {f g : ℕ → ℕ}

theorem vec_join (n m : ℕ) (f : ℕ → ℕ) :
    vec (n+m) f = vec n f + base^n * vec m (fun j => f (n+j)) := by
  rw [vec,vec,vec,sum_range_add,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [pow_add,mul_assoc]

def crop (n x : ℕ) := x &&& (bound n-1)
def advance (n x : ℕ) := x >>> (64*n)
def push (n x : ℕ) := x <<< (64*n)

theorem crop_eq (n x : ℕ) : crop n x = x % base^n := by
  rw [crop,bound,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,← bound_pow,
    bound,Nat.shiftLeft_eq,one_mul]

theorem advance_eq (n x : ℕ) : advance n x = x / base^n := by
  rw [advance,Nat.shiftRight_eq_div_pow,pow_mul,base_two]

theorem push_eq (n x : ℕ) : push n x = base^n*x := by
  rw [push,Nat.shiftLeft_eq,pow_mul,base_two,mul_comm]

theorem crop_vec (hf : Fits (n+m) f) :
    crop n (vec (n+m) f) = vec n f := by
  rw [crop_eq,vec_join,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  exact vec_lt (fun i hi => hf i (by omega))

theorem advance_vec (hf : Fits (n+m) f) :
    advance n (vec (n+m) f) = vec m (fun j => f (n+j)) := by
  have h : Fits n f := fun i hi => hf i (by omega)
  rw [advance_eq,vec_join,Nat.add_mul_div_left _ _ (pow_pos base_pos _),
    Nat.div_eq_of_lt (vec_lt h),zero_add]

def rotate (n k x : ℕ) := advance k x + push (n-k) (crop k x)

theorem rotate_eq (hf : Fits n f) (hk : k ≤ n) :
    rotate n k (vec n f) = vec n (fun j => f ((j+k)%n)) := by
  let m := n-k
  have hkm : k+m=n := Nat.add_sub_of_le hk
  have hm : Fits (k+m) f := hkm.symm ▸ hf
  have hx : vec n f = vec (k+m) f := by rw [hkm]
  have hy : ∀ g, vec n g = vec m g + base^m * vec k (fun j => g (m+j)) := by
    intro g
    rw [← vec_join,add_comm m,hkm]
  rw [rotate,hx,advance_vec hm,crop_vec hm,push_eq,hy]
  congr 1
  · refine vec_congr fun j hj => ?_
    rw [Nat.mod_eq_of_lt (by omega : j+k<n),add_comm j k]
  · refine congrArg (base^m * ·) (vec_congr fun j hj => ?_)
    rw [show m+j+k=n+j by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : j<n)]

def stride (t : ℕ) := 3281^t % 6561
def offset (t c : ℕ) := (2^t % 6561 * c) % 6561
def layout (t : ℕ) (f : ℕ → ℕ) := vec 6561 (fun j => f ((stride t * j) % 6561))

theorem stride_offset (t c : ℕ) : stride t * offset t c ≡ c [MOD 6561] := by
  have h : 3281*2 ≡ 1 [MOD 6561] := by decide
  have h' := (h.pow t).mul_right c
  rw [mul_pow,one_pow,one_mul,mul_assoc] at h'
  exact ((Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).trans
    ((Nat.mod_modEq _ _).mul_right c))).trans h'

theorem double_step (t c : ℕ) (hf : Fits 6561 f) :
    rotate 6561 (offset t c) (layout t f) =
      layout (t+1) (fun i => f ((2*i+c)%6561)) := by
  have h : Fits 6561 (fun j => f ((stride t*j)%6561)) :=
    fun j _ => hf _ (Nat.mod_lt _ (by decide))
  have hk : offset t c ≤ 6561 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  rw [layout,rotate_eq h hk,layout]
  refine vec_congr fun j _ => congrArg f ?_
  rw [Nat.mul_mod_mod,mul_add]
  have h2 : 2 * stride (t+1) ≡ stride t [MOD 6561] := by
    have hd : (2*3281) ≡ 1 [MOD 6561] := by decide
    have he := hd.mul_right (3281^t)
    rw [mul_assoc,one_mul,← pow_succ'] at he
    unfold Nat.ModEq stride
    rw [Nat.mul_mod_mod,Nat.mod_mod]
    exact he
  have he := h2.symm.mul_right j
  rw [mul_assoc] at he
  exact (he.trans ((Nat.mod_modEq _ _).symm.mul_left 2)).add (stride_offset t c)

def numerator (p a b : ℕ) := (1073741824-p)*a+p*b+4294967295
def blend (n p x y : ℕ) :=
  slice n 34 30 ((1073741824-p)*x+p*y+4294967295*repeatOnes n)

theorem blend_eq {p : ℕ} (hp : p ≤ 1073741824)
    (hf : ∀ j<n, f j < 8589934592) (hg : ∀ j<n, g j < 8589934592) :
    blend n p (vec n f) (vec n g) =
      vec n (fun j => numerator p (f j) (g j) / 1073741824) := by
  have fit : Fits n (fun j => numerator p (f j) (g j)) := by
    intro j hj
    specialize hf j hj
    specialize hg j hj
    have h := Nat.mul_le_mul_left (1073741824-p) (Nat.le_of_lt hf)
    have h' := Nat.mul_le_mul_left p (Nat.le_of_lt hg)
    dsimp only [numerator,base]
    omega
  rw [blend,vec_mul,vec_mul,copies,vec_sum,vec_sum,slice_eq _ _ (by decide)]
  refine vec_congr fun j hj => ?_
  change digit (vec n (fun i => numerator p (f i) (g i))) j / 1073741824 % 17179869184 = _
  rw [digit_vec fit hj,Nat.mod_eq_of_lt]
  exact (Nat.div_lt_iff_lt_mul (by decide)).2 (fit j hj)

theorem lane_peak (hx : ∀ j<n, f j<high) (hy : ∀ j<n, g j<high) :
    peak n (vec n f) (vec n g) = vec n (fun j => max (f j) (g j)) := by
  let w := fun j => if g j ≤ f j then (1:ℕ) else 0
  have hw : ∀ j<n, w j ≤ 1 := by intro j _; unfold w; split <;> decide
  have fx : Fits n f := fun j hj => (hx j hj).trans (by decide)
  have fy : Fits n g := fun j hj => (hy j hj).trans (by decide)
  have h (j : ℕ) (hj : j<n) : g j*w j ≤ g j :=
    (Nat.mul_le_mul_left _ (hw j hj)).trans_eq (Nat.mul_one _)
  rw [peak,flags_eq hx hy,select_eq fx hw,select_eq fy hw,vec_diff h,vec_sum]
  refine vec_congr fun j _ => ?_
  unfold w
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

def fold3 (x : ℕ) :=
  let hi := advance 2187 x
  peak 2187 (crop 2187 x) (peak 2187 (crop 2187 hi) (advance 2187 hi))

def folded (f : ℕ → ℕ) (j : ℕ) := max (f j) (max (f (2187+j)) (f (4374+j)))

theorem fold3_eq (hf : ∀ i<6561, f i<high) : fold3 (vec 6561 f) = vec 2187 (folded f) := by
  let g := fun i => f (2187+i)
  have ha : Fits (2187+4374) f := fun i hi => (hf i hi).trans (by decide)
  have hb : Fits (2187+2187) g := fun i hi => (hf (2187+i) (by omega)).trans (by decide)
  have hl : ∀ i<2187, f i<high := fun i hi => hf i (by omega)
  have hc : ∀ i<2187, g i<high := fun i hi => hf _ (by omega)
  have hd : ∀ i<2187, g (2187+i)<high := fun i hi => hf _ (by omega)
  have he : ∀ i<2187, max (g i) (g (2187+i)) < high :=
    fun i hi => max_lt (hc i hi) (hd i hi)
  change fold3 (vec (2187+4374) f) = _
  unfold fold3
  rw [advance_vec ha,crop_vec ha]
  change peak _ _ (peak _ (crop 2187 (vec (2187+2187) g)) (advance 2187 (vec (2187+2187) g))) = _
  rw [crop_vec hb,advance_vec hb,lane_peak hc hd,lane_peak hl he]
  exact vec_congr fun i _ => by simp only [folded,g,← add_assoc]

#print axioms fold3_eq
#print axioms double_step
#print axioms blend_eq

end CollatzLocal.TritCube.Path.Fan.Jet.High
end
