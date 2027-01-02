module
public import FanVectorStep

/-! One 64-bit lane per entry of a potential. The low row address goes
through trit six, seven or eight, and the upper six trits select the lane. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Plane
open Batch PredictJet _root_.CollatzLocal.TritCube.Path.Fan.Vector
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 150000

inductive Depth where
  | d12 | d13 | d14
  deriving DecidableEq

def group : Depth → ℕ
  | .d12 => 243
  | .d13 => 729
  | .d14 => 2187

def pitch (d : Depth) := 3 * group d
def size (d : Depth) := pitch d * 729

structure Coeff where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def Coeff.ok (q : Coeff) : Prop :=
    q.a < 2^61 ∧ q.b < 2^30 ∧ q.c < 2^30 ∧ q.d < 2^61 ∧ q.e < 2^30

instance (q : Coeff) : Decidable q.ok := by unfold Coeff.ok; infer_instance

def cell (get : ℕ → ℕ) (r j : ℕ) := digit (get r) j % 2147483648
def row (get : ℕ → ℕ) (r : ℕ) := slice 729 31 0 (memo get r)

def value (d : Depth) (get : ℕ → ℕ) (x : ℕ) :=
  cell get (x%pitch d) (x/pitch d%729)

def skip (d : Depth) (get : ℕ → ℕ) (r : ℕ) :=
  rotate 729 (2*r/pitch d) (row get (2*r%pitch d))

def liftRow (d : Depth) (get : ℕ → ℕ) (z : ℕ) :=
  braid (fold3 (row get z)) (fold3 (row get (z+group d))) (fold3 (row get (z+2*group d)))

def arm (d : Depth) (get : ℕ → ℕ) (r : ℕ) :=
  rotate 729 (2*r/pitch d) (liftRow d get ((2*r-1)/3%group d))

def liftAt (d : Depth) (get : ℕ → ℕ) (z j : ℕ) :=
  folded (cell get (z+group d*(j%3))) (j/3)

theorem row_eq (get : ℕ → ℕ) (r : ℕ) :
    row get r = vec 729 (cell get r) := by
  rw [row,memo_eq,slice_eq _ _ (by decide)]
  simp
  rfl

theorem cell_lt (get : ℕ → ℕ) (r j : ℕ) : cell get r j < 2147483648 :=
  Nat.mod_lt _ (by decide)

theorem value_lt (d : Depth) (get : ℕ → ℕ) (x : ℕ) :
    value d get x < 2147483648 := cell_lt ..

theorem periodic (d : Depth) (get : ℕ → ℕ) (x : ℕ) :
    value d get (x % size d) = value d get x := by
  unfold value size
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self,Nat.mod_mod]

theorem liftAt_lt (d : Depth) (get : ℕ → ℕ) (z j : ℕ) :
    liftAt d get z j < 2147483648 :=
  max_lt (cell_lt ..) (max_lt (cell_lt ..) (cell_lt ..))

theorem folded_bound (get : ℕ → ℕ) (r : ℕ) : Fits 243 (folded (cell get r)) := by
  intro j _
  exact max_lt ((cell_lt ..).trans (by decide))
    (max_lt ((cell_lt ..).trans (by decide)) ((cell_lt ..).trans (by decide)))

theorem liftRow_eq (d : Depth) (get : ℕ → ℕ) (z : ℕ) :
    liftRow d get z = vec 729 (liftAt d get z) := by
  have hp (r : ℕ) : fold3 (row get r) = vec 243 (folded (cell get r)) := by
    rw [row_eq,fold3_eq (fun j _ => (cell_lt get r j).trans (by decide))]
  rw [liftRow,hp,hp,hp,braid_eq (folded_bound _ _) (folded_bound _ _) (folded_bound _ _)]
  refine vec_congr fun j _ => ?_
  rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with hj|hj|hj
  all_goals simp [liftAt,braided,hj,mul_comm 2]

def skipAt (d : Depth) (get : ℕ → ℕ) (r j : ℕ) :=
  cell get (2*r%pitch d) ((j+2*r/pitch d)%729)

def armAt (d : Depth) (get : ℕ → ℕ) (r j : ℕ) :=
  liftAt d get ((2*r-1)/3%group d) ((j+2*r/pitch d)%729)

theorem skip_eq (d : Depth) (get : ℕ → ℕ) (r : ℕ) (hr : r<pitch d) :
    skip d get r = vec 729 (skipAt d get r) := by
  have hk : 2*r/pitch d≤729 := by cases d <;> simp [pitch,group] at * <;> omega
  rw [skip,row_eq,rotate_eq (fun j _ => (cell_lt ..).trans (by decide)) hk]
  rfl

theorem arm_eq (d : Depth) (get : ℕ → ℕ) (r : ℕ) (hr : r<pitch d) :
    arm d get r = vec 729 (armAt d get r) := by
  have hk : 2*r/pitch d≤729 := by cases d <;> simp [pitch,group] at * <;> omega
  rw [arm,liftRow_eq,rotate_eq (fun j _ => (liftAt_lt ..).trans (by decide)) hk]
  rfl

#print axioms periodic
#print axioms arm_eq
end CollatzLocal.TritCube.Path.Fan.Plane
end
