module
public import FanTwinQuadLogical

/-! A repeated nine-lane word replaces two nested interlaces. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad.Raw
open Jet.High Batch
open Tide.Pack.Raw (State patch nil)
set_option maxHeartbeats 42000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 1500000

def short (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => short f n + Batch.base^n * f n

def tiles : ℕ → ℕ
  | 0 => 0
  | n+1 => tiles n + Batch.base^(9*n)

theorem short_eq (f : ℕ → ℕ) (n : ℕ) : short f n = vec n f := by
  induction n with
  | zero => simp [short,vec]
  | succ n ih =>
    rw [short,ih,vec_join n 1 f]
    simp [vec]

theorem tiles_eq (f : ℕ → ℕ) (n : ℕ) :
    tiles n * vec 9 f = vec (9*n) (fun j => f (j%9)) := by
  induction n with
  | zero => simp [tiles,vec]
  | succ n ih =>
    rw [tiles,add_mul,ih,Nat.mul_succ,vec_join (9*n) 9]
    have h : vec 9 f = vec 9 (fun j => f ((9*n+j)%9)) := by
      refine vec_congr fun i hi => ?_
      rw [show (9*n+i)%9=i by omega]
    rw [←h]

def pattern := ((1 <<< 419904 : ℕ)-1) / ((1 <<< 576 : ℕ)-1)
theorem pattern_eq : tiles 729 = pattern := by decide +kernel

def fast (sg flip : Bool) (r : ℕ) : ℕ :=
  pattern * short (fun i => seed sg flip (r + 243*i)) 9

theorem fast_eq (sg flip : Bool) : fast sg flip = loaded sg flip := by
  funext r
  rw [fast,short_eq,←pattern_eq,tiles_eq,frame0,frame,Tide.Pack.D13.packed,layout]
  refine vec_congr fun i hi => ?_
  rw [show stride 0*i%6561 = i from by rw [show stride 0 = 1 from rfl,one_mul,Nat.mod_eq_of_lt hi],
    logical,seed_raw]
  rw [show (r+243*(i%9))%2187=(r+243*i)%2187 by omega]

def fastPrev (u : Bool) (t : Nat) (a b c e : Pair) (s : Bool) : State :=
  if t=0 then fast u s else
  let w := if t=1 then fast u s else
    let z := if t=2 then fast u s else
      let y := if t=3 then fast u s else patch 13 (t-4) nil (pick e s)
      patch 13 (t-3) y (pick c s)
    patch 13 (t-2) z (pick b s)
  patch 13 (t-1) w (pick a s)

theorem fastPrev_eq (u : Bool) (t : Nat) (a b c e : Pair) (s : Bool) :
    fastPrev u t a b c e s = prev u t a b c e s := by
  simp only [fastPrev,prev,view,fast_eq]

theorem fastPiece {u s : Bool} {t : Nat} {a b c e : Pair} {v : State}
    {cap i n : Nat}
    (h : sweep t (fastPrev u t a b c e s) (fastPrev u t a b c e (!s)) v cap i n = true) :
    EqAt t (prev u t a b c e s) (prev u t a b c e (!s)) v cap i (i+n) := by
  rw [fastPrev_eq,fastPrev_eq] at h
  exact piece h

#print axioms fast_eq
#print axioms fastPiece
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad.Raw
end
