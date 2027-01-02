module
public import FanPlaneBase

/-! Integer tests for a positive affine bound in 729 lanes. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Plane
open Batch _root_.CollatzLocal.TritCube.Path.Fan.Vector
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 150000


def here (get : ℕ → ℕ) (r j : ℕ) := cell get r (365*j%729)
def idx (d : Depth) (x : ℕ) := (2*(x/pitch d))%729

theorem idx_lt (d : Depth) (x : ℕ) : idx d x < 729 := Nat.mod_lt _ (by decide)

theorem here_eq (d : Depth) (get : ℕ → ℕ) (x : ℕ) :
    here get (x%pitch d) (idx d x) = value d get x := by
  unfold value here idx
  rw [show ∀ a : ℕ, 365*(2*a%729)%729=a%729 by intro a;omega]

theorem doubled (d : Depth) (x : ℕ) :
    2*(x%pitch d)%pitch d=2*x%pitch d ∧
    (idx d x+2*(x%pitch d)/pitch d)%729=2*x/pitch d%729 := by
  refine ⟨Nat.mul_mod_mod ..,?_⟩
  rw [idx,Nat.mod_add_mod]
  exact congrArg (fun z : ℕ => z%729)
    (show 2*(x/pitch d)+2*(x%pitch d)/pitch d=2*x/pitch d by
      cases d <;> simp only [pitch,group] <;> omega)

theorem skipAt_eq (d : Depth) (get : ℕ → ℕ) (x : ℕ) :
    skipAt d get (x%pitch d) (idx d x) = value d get (2*x) := by
  rw [skipAt,(doubled d x).1,(doubled d x).2]
  rfl

theorem child (d : Depth) (get : ℕ → ℕ) (y : ℕ) (hy : y%3≠0) :
    value d get ((y-1)/3) ≤
      liftAt d get ((y%pitch d-1)/3%group d) (y/pitch d%729) := by
  have he : (y%pitch d-1)/3%group d+group d*(y/pitch d%729%3) =
      (y-1)/3%pitch d := by
    cases d <;> simp only [pitch,group] <;> omega
  have hh : (y-1)/3/pitch d%729=(y/pitch d%729)/3 ∨
      (y-1)/3/pitch d%729=243+(y/pitch d%729)/3 ∨
      (y-1)/3/pitch d%729=486+(y/pitch d%729)/3 := by
    cases d <;> simp only [pitch,group] <;> omega
  rw [value,liftAt,he,folded]
  rcases hh with hk | hk | hk <;> rw [hk] <;> omega

theorem armAt_bound (d : Depth) (get : ℕ → ℕ) (x : ℕ) (hx : x%3≠0) :
    value d get ((2*x-1)/3) ≤ armAt d get (x%pitch d) (idx d x) := by
  have he : (2*(x%pitch d)-1)/3%group d=(2*x%pitch d-1)/3%group d := by
    have key0 (z : ℕ) (hz : z%3≠0) : (z-1)/3=z/3 := by omega
    have dvd : 3 ∣ pitch d := by cases d <;> decide
    have h0 := key0 (2*(x%pitch d)) (by rw [Nat.mul_mod,Nat.mod_mod_of_dvd _ dvd]; omega)
    have h1 := key0 (2*x%pitch d) (by rw [Nat.mod_mod_of_dvd _ dvd]; omega)
    rw [h0,h1,←(doubled d x).1]
    change _ = 2*(x%pitch d)%(3*group d)/3%group d
    rw [Nat.mod_mul_right_div_self,Nat.mod_mod]
  rw [armAt,he,(doubled d x).2]
  exact child d get _ (by omega)

#print axioms armAt_bound
end CollatzLocal.TritCube.Path.Fan.Plane
end
