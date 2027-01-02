module
public import FanTideMaskData
public import FanJetHigh

/-! Predictor envelope. The scale of one is 2^30. Date zero evaluates
the signed observable on the first transition. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
open Jet.High
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def scale : ℕ := 1073741824

structure Params where
  share : ℕ → ℕ
  seed : ℕ → ℕ

def share (r : ℕ) : ℕ :=
  (2147483648 * maskB r + maskWN r) / (2 * maskWN r)

def denom (u y : ℕ) : ℕ := max 1 ((maskWN y)^u)
def cand (u : ℕ) (up mark : Bool) (y : ℕ) : ℕ :=
  let z := (maskWN y - 2*maskHN y)^u
  if up = (if mark then decide (u%2=0) else true)
    then denom u y + z else denom u y - z

def seed (u : ℕ) (up : Bool) (r : ℕ) : ℕ :=
  let y := 2*r
  let z := (2*r-1)/3
  let a := maskA r * cand u up false y * denom u z
  let b := maskB r * cand u up true z * denom u y
  let d := 2*maskWN r * denom u y * denom u z
  (scale*(a+b)+d-1)/d

def params (u : ℕ) (up : Bool) : Params := ⟨share, seed u up⟩

def lifts (d : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  max (f i) (max (f (3^(d-1)+i)) (f (2*3^(d-1)+i)))

def logical (d : ℕ) (p : Params) : ℕ → ℕ → ℕ
  | 0, x => p.seed (x%729)
  | t+1, x =>
    let f := logical d p t
    let a := f (2*x%3^d)
    if x%9 = 2 ∨ x%9 = 8 then
      numerator (p.share (x%243)) a (lifts d f ((2*x-1)/3%3^(d-1))) / 1073741824
    else a

theorem share_le (x : ℕ) : share x ≤ 1073741824 := by
  have hm := mask_sum x
  by_cases h : maskWN x = 0
  · simp [share,h]
  · apply Nat.le_of_lt_succ
    rw [share,Nat.div_lt_iff_lt_mul (by omega)]
    omega

#print axioms share_le
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
end
