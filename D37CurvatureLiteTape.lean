module
public import D37CurvatureLiteCore
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman.Tape

/-- One-based suffix and record tables. Suffix zero names the empty list. -/
def frame (f : Nat) : Frame := ⟨f%16, (f>>>4)%16, (f>>>8)%4096⟩
def down (f : Nat) := f >>> 20

def layers (B : Nat → Nat) (f : Nat) : List Frame :=
  if _h : down (B f) < f then frame (B f) :: layers B (down (B f)) else []
termination_by f

def kind (z : Nat) := z%2
def ix (z : Nat) := (z>>>1)%1024
def state (z : Nat) := (z>>>11)%16777216
def level (z : Nat) := (z>>>35)%32768
def weight (z : Nat) := (z>>>50)%131072
def left (z : Nat) := (z>>>67)%8
def right (z : Nat) := (z>>>70)%8
def x (z : Nat) := (z>>>73)%4294967296
def y (z : Nat) := (z>>>105)%4294967296
def zed (z : Nat) := z>>>137

def link (L : Nat → Nat) (t k key f s p : Nat) :=
  decide (0<k) && decide (k<t) && decide (kind (L k)=key) &&
  decide (ix (L k)=f) && decide (state (L k)=s) && decide (p ≤ level (L k))

def mark (L : Nat → Nat) (f : Frame) (t z k i : Nat) :=
  decide (i < f.n) && decide (used (state z) i < f.v) &&
  link L t k 0 (ix z) (bump (state z) i) (level z)

def fare (a b : Nat) := if b ≤ a then b + bonus (a-b) else a + bonus (b-a)

def branches (L : Nat → Nat) (f : Frame) (t z : Nat) :=
  if weight z = 0 then true else
    mark L f t z (y z) (left z) &&
    if right z = 7 then decide (weight z ≤ weight (L (y z))+1000) else
      mark L f t z (zed z) (right z) &&
      decide (used (state z) (left z)%2 ≠ used (state z) (right z)%2) &&
      decide (weight z ≤ fare (weight (L (y z))) (weight (L (zed z))))

def exit (B L : Nat → Nat) (f : Frame) (t z g : Nat) :=
  if g=0 then true else
    decide (down (B g)<g) &&
    link L t (x z) 1 g (carry f (frame (B g)) (state z)) (level z) &&
    decide (weight (L (x z))=0)

def piece (L : Nat → Nat) (f : Frame) (t z : Nat) :=
  link L t (x z) 0 (ix z) (state z) 0 &&
  decide ((level z)^2*den f ≤ (weight z)^2*den f + 4*(weight (L (x z)))^2) &&
  if level z ≤ level (L (x z)) then true else
    link L t (y z) 1 (ix z) (state z) (level z) &&
    decide (weight (L (y z)) ≤ level (L (x z)))

def check (B L : Nat → Nat) (t : Nat) : Bool :=
  let z := L t
  let f := frame (B (ix z))
  let g := down (B (ix z))
  decide (g < ix z) &&
  if kind z = 0 then exit B L f t z g && branches L f t z else piece L f t z

def scan (B L : Nat → Nat) (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => scan B L a n && check B L (a+n+1)

def reply (L : Nat → Nat) (N k f p : Nat) :=
  link L (N+1) k 1 f 0 p && decide (weight (L k)=0)

def Verified (B L : Nat → Nat) (N : Nat) := ∀ k : Nat, 1 ≤ k → k ≤ N → check B L k = true

theorem scan_ok {B L : Nat → Nat} {a n : Nat} (h : scan B L a n = true) :
    ∀ k, a < k → k ≤ a+n → check B L k = true := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    intro k hk hu
    by_cases he : k=a+n+1
    · rw [he]
      exact h.2
    exact ih h.1 k hk (by omega)

theorem none (B L : Nat → Nat) : Verified B L 0 := by intros k h h'; omega

theorem Verified.more {B L : Nat → Nat} {a n : Nat} (h : Verified B L a)
    (g : scan B L a n = true) : Verified B L (a+n) := by
  intro k hk hu
  by_cases e : k ≤ a
  · exact h k hk e
  exact scan_ok g k (by omega) hu

#print axioms scan_ok
#print axioms Verified.more
end CollatzLocal.Narrow.DensityRoute.Port.Bellman.Tape
end
