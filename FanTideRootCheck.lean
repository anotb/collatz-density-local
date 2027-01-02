module
public import FanTideRootAux
public import FanPlaneRange
public import FanPlaneFastRead

/-!
# Uniform likelihood estimate for the five-trit mask

The proposed potential is stored in Pulse/Root/tide.bin. For each unit
of the thirteen-trit modulus the packed inequality checks the two branches
simultaneously and covers all three possible lifts of the marked child.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 150000

set_option maxHeartbeats 180000000
set_option maxRecDepth 25000

def rootPlane : ℕ → ℕ := fastPlane% "../Pulse/Root/tide.bin"
def rootTable (x : ℕ) : Plane.Coeff :=
  ⟨0,rootCoeff x false,rootCoeff x true,0,949849900⟩

def rootVN := Plane.value .d13 rootPlane

set_option Elab.async false

private theorem row0 : Plane.Valid .d13 rootPlane rootTable 1000000000 1343000000 0 729 :=
  Plane.part 0 729 (by decide +kernel)

private theorem row1 : Plane.Valid .d13 rootPlane rootTable 1000000000 1343000000 729 1458 :=
  Plane.part 729 729 (by decide +kernel)

private theorem row2 : Plane.Valid .d13 rootPlane rootTable 1000000000 1343000000 1458 2187 :=
  Plane.part 1458 729 (by decide +kernel)

theorem root_checks : Plane.check .d13 rootPlane rootTable 1000000000 1343000000 = true :=
  ((row0.join row1).join row2).checked (by decide) (by decide)

theorem rootCap : RootCap rootVN := by
  intro x hx
  obtain ⟨lo,hi,lin⟩ := Plane.certified root_checks x hx
  refine ⟨lo,hi,?_⟩
  simp only [rootTable,Nat.zero_add] at lin
  exact lin

theorem maskRoot_mean_le (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (edgeProduct maskRoot x) ≤ (9498499/10000000:ℝ)^t * (1343/1000) :=
  rootCap.mean_le x t hx

theorem likelihood {x t m k F : ℕ} {B : Finset ℕ} {a θ K U : ℝ}
    (hx : x%3 ≠ 0) (ha : 1 ≤ a) (hθ : 0 < θ) (hU : 6*2^t * θ^12 ≤ U)
    (hk : mean maskLaw x t (fun w => a^(rank w)) ≤ K)
    (hg : gain x t m k B ≤ 1/2^F) :
    mean maskLaw x t (fun w => miss m B (x,w)) ≤
      K/a^(k+1) + ((9498499/10000000:ℝ)^t * (1343/1000))/θ + U/2^F :=
  failed_miss maskFlow maskRootBound hx (fun y _ => maskW_div x y hx) ha hθ hU hk
    (maskRoot_mean_le x t hx) hg

#print axioms root_checks
#print axioms maskRoot_mean_le
#print axioms likelihood
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
