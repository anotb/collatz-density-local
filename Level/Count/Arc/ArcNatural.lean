module

public import Level.Count.Arc.ArcCycle

/-!
# Natural number evaluation of the exact midpoint coordinates

At the inner product the input offsets are 2^67. Add an offset 2^80
to the two quotients, then cancel that offset inside the two cubic
products. At the outer quotient saturating subtraction is precisely
the nonnegative encoding of the desired coordinate. No change of
angle approximation is needed.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger Column LiftCycle
open Orbit (scale packedPhase smallTable largeTable)

set_option maxHeartbeats 900000

/-- Normalize the integer before indexing a shared lookup. -/
def indexed {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | i+1 => f (i+1)

theorem indexed_eq {α : Type} (f : ℕ → α) (i : ℕ) : indexed f i = f i := by
  cases i <;> rfl

def lookup (data i : ℕ) : Pair ℕ :=
  let v := data >>> (136*i)
  ⟨v % 2^68,(v >>> 68) % 2^68⟩

def compose (a b : Pair ℕ) : Pair ℕ :=
  let c := 2^67
  let k := 2^80*scale
  ⟨(a.x*b.x+c*(a.y+b.y)+k-(a.y*b.y+c*(a.x+b.x)))/scale,
   (a.x*b.y+a.y*b.x+2*c*c+k-c*(a.x+a.y+b.x+b.y))/scale⟩

def coarse (q : ℕ) : Pair ℕ :=
  compose (indexed (lookup smallTable) (q%256)) (indexed (lookup largeTable) (q/256%256))

def outer (x y : ℕ) : ℕ :=
  (R48*x+2^49*(polyD*scale)-R48*y)/(polyD*scale)

def polish (p : Pair ℕ) (u : ℕ) : Pair ℕ :=
  let a := 6*R48^3
  let b := 3*R48*u^2
  let c := 6*R48^2*u
  let d := u^3
  let k := 2^80
  ⟨outer (p.x*a+p.y*d+k*(b+c)) (p.x*b+p.y*c+k*(a+d)),
   outer (p.x*c+p.y*a+k*(d+b)) (p.x*d+p.y*b+k*(c+a))⟩

def exactPhase (m d : ℕ) : Pair ℕ :=
  polish (indexed coarse (m*65536/d%65536)) (fineAngle (m*65536%d) d)

def fill (p : ℕ → Pair ℕ) : Pair ℕ :=
  ⟨collect (fun j => (p j).x) 64,collect (fun j => (p j).y) 64⟩

def precise (i l t : ℕ) : Pair ℕ :=
  fill fun j => exactPhase ((2*i+1)*3^(lo (t+1)+j-1)) (2^(l+1)*2^(t+1))

def dyadicSlab (h k : ℕ) : Pair ℕ :=
  fill fun j => exactPhase (3^((64*k+j)%size h) % 2^h) (2^h)

private theorem inner_eq {a b : ℕ} {x : ℤ} (hb : b ≤ 2^80 * scale)
    (he : (a:ℤ) - b = x) : (((a+2^80*scale-b)/scale : ℕ) : ℤ) =
        2^80 + x / (scale:ℤ) := by
  subst x
  unfold scale at *
  omega

theorem coarse_x (q : ℕ) :
    ((coarse q).x : ℤ) = 2^80 + (packedPhase q).x := by
  let a := lookup smallTable (q%256)
  let b := lookup largeTable (q/256%256)
  have hl : a.y*b.y ≤ 2^68*2^68 :=
    Nat.mul_le_mul (Nat.mod_lt _ (by decide)).le (Nat.mod_lt _ (by decide)).le
  have hx : a.x < 2^68 := Nat.mod_lt _ (by decide)
  have hy : b.x < 2^68 := Nat.mod_lt _ (by decide)
  have hu : a.y*b.y+2^67*(a.x+b.x) ≤ 2^80*scale := by
    unfold scale
    omega
  rw [coarse,indexed_eq,indexed_eq,compose,packedPhase,Orbit.Pair.times]
  refine inner_eq hu ?_
  simp only [a,b,lookup,Orbit.digitPair]
  push_cast
  ring

theorem coarse_y (q : ℕ) :
    ((coarse q).y : ℤ) = 2^80 + (packedPhase q).y := by
  let a := lookup smallTable (q%256)
  let b := lookup largeTable (q/256%256)
  have hx : a.x < 2^68 := Nat.mod_lt _ (by decide)
  have hy : a.y < 2^68 := Nat.mod_lt _ (by decide)
  have hx' : b.x < 2^68 := Nat.mod_lt _ (by decide)
  have hy' : b.y < 2^68 := Nat.mod_lt _ (by decide)
  have hu : 2^67*(a.x+a.y+b.x+b.y) ≤ 2^80*scale := by
    unfold scale
    omega
  rw [coarse,indexed_eq,indexed_eq,compose,packedPhase,Orbit.Pair.times]
  refine inner_eq hu ?_
  simp only [a,b,lookup,Orbit.digitPair]
  push_cast
  ring

private theorem outer_eq {a b : ℕ} {x : ℤ} (he : (a:ℤ) - b = x) :
    outer a b = code (2^49) (R48*x / ((polyD*scale : ℕ) : ℤ)) := by
  subst x
  unfold outer polyD code scale R48
  omega

theorem exactPhase_x (m d : ℕ) :
    (exactPhase m d).x = code (2^49) (phasePoint m d).x := by
  simp only [exactPhase,indexed_eq,phasePoint,rounded,dotX,polish]
  refine outer_eq ?_
  unfold polyX polyY
  push_cast
  rw [coarse_x,coarse_y]
  ring

theorem exactPhase_y (m d : ℕ) :
    (exactPhase m d).y = code (2^49) (phasePoint m d).y := by
  simp only [exactPhase,indexed_eq,phasePoint,rounded,dotY,polish]
  refine outer_eq ?_
  unfold polyX polyY
  push_cast
  rw [coarse_x,coarse_y]
  ring

theorem fill_eq (p d : ℕ → ℕ) :
    fill (fun i => exactPhase (p i) (d i)) =
      collectPair (fun i => phasePoint (p i) (d i)) := by
  simp only [fill,collectPair,exactPhase_x,exactPhase_y]

theorem precise_eq (i l t : ℕ) : precise i l t = staticVec i l t := by
  unfold precise staticVec base
  exact fill_eq (fun j => (2*i+1)*3^(lo (t+1)+j-1)) (fun _ => 2^(l+1)*2^(t+1))

theorem dyadicSlab_eq (h k : ℕ) : dyadicSlab h k = slab h k := by
  unfold dyadicSlab slab ringPoint table
  exact fill_eq (fun j => 3^((64*k+j)%size h) % 2^h) (fun _ => 2^h)

def staticFast (i l t : ℕ) : Pair ℕ := indexed (precise i l) t

def feeFast (l t : ℕ) : ℕ := indexed (staticFee l) t

def cached (T : Bank) : Bank := fun h k => indexed (fun a => indexed (T a) k) h

theorem cached_eq (T : Bank) : cached T = T := by
  funext h k
  simp only [cached,indexed_eq]

def prepared (i l : ℕ) : ℕ → Ticket
  | 0 => initial
  | t+1 => step t (prepared i l t) (staticFast i l t) (feeFast l t)

theorem prepared_eq (i l t : ℕ) : prepared i l t = warm i l t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [prepared,warm,ih,staticFast,feeFast,indexed_eq,indexed_eq,precise_eq]

def proceed (T : Bank) (i l u h : ℕ) (neg : Bool) (r : ℕ) (q : Ticket) : Ticket :=
  let t := u+h
  step t q (combine (staticFast i l t) (cyclic (cached T) (h+1) neg r t)) (feeFast l t)

theorem proceed_eq (T : Bank) (i l u h : ℕ) (neg : Bool) (r : ℕ) (q : Ticket) :
    proceed T i l u h neg r q = follow T i l u h neg r q := by
  simp only [proceed,follow,staticFast,feeFast,indexed_eq,precise_eq,cached_eq]

def checkBank (T : Bank) (h : ℕ) : Bool :=
  Five.Baby.checkTo (fun k => samePair (T h k) (dyadicSlab h k)) ((size h-1)/64+2)

theorem checkBank_eq (T : Bank) (h : ℕ) : checkBank T h = bankCheck T h := by
  simp only [checkBank,bankCheck,dyadicSlab_eq]

end CollatzLocal.Narrow.Trace
end
