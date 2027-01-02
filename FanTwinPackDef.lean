module
public import FanTidePackDef

/-! Fixed-scale upper envelope. The first sign belongs to L. The second
sign belongs to R and is reversed after each marked step. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack
open Tide Jet.High
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def jump (x : ℕ) (v : Bool) : ℕ := if v then (2*x-1)/3 else 2*x

def alternate (z : ℕ) (u : Bool) : ℕ :=
  if u then (z+243*(z%2))/2 else (3*z+244)/2

def den (x : ℕ) : ℕ := max 1 (maskWN x)
def side (pos : Bool) (x : ℕ) : ℕ :=
  if pos then maskWN x - maskHN x else maskHN x

/-- The numerator and positive denominator of p·(1+sg·E)/2 + (1-p)·(1+flip·χ(alt))/2. -/
def cell (sg flip v u : Bool) (y : ℕ) : ℕ × ℕ :=
  let z := jump y u
  let a := alternate z u
  (side (!u) z * side (sg != v) y * den a + side u z * side flip a * den y,
   den z * den y * den a)

def mix (x : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  (maskA x * a.1 * b.2 + maskB x * b.1 * a.2, den x * a.2 * b.2)

def row (sg flip v : Bool) (x : ℕ) : ℕ × ℕ :=
  let y := jump x v
  mix y (cell sg flip v false y) (cell sg flip v true y)

def ratio (sg flip : Bool) (x : ℕ) : ℕ × ℕ :=
  mix x (row sg flip false x) (row sg flip true x)

def seed (sg flip : Bool) (r : ℕ) : ℕ :=
  let a := ratio sg flip r
  (1073741824*a.1+a.2-1)/a.2

def logical (sg : Bool) : ℕ → Bool → ℕ → ℕ
  | 0, flip, x => seed sg flip (x%2187)
  | t+1, flip, x =>
    let a := logical sg t flip (2*x%3^16)
    if x%9 = 2 ∨ x%9 = 8 then
      numerator (Tide.Pack.share (x%243)) a
        (Tide.Pack.lifts 16 (logical sg t (!flip)) ((2*x-1)/3%3^15)) / 1073741824
    else a

theorem den_pos (x : ℕ) : 0 < den x := by unfold den; omega
#print axioms den_pos
end CollatzLocal.TritCube.Path.Fan.Twin.Pack
end

