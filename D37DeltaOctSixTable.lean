module
public import D37DeltaOctSixPrice
import Mathlib.Tactic.NormNum

/-! The eight rational certificates for the three possible upper counts. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Six
set_option maxRecDepth 8192
set_option maxHeartbeats 6400000

def Fits1 (q c m p n b : ℝ) : Prop := Valid q c m p n b ∧ 5*m+p+4*n+3*b ≤ 0
def Fits2 (q c m p n b : ℝ) : Prop := Valid q c m p n b ∧ 5*m+2*p+2*n+4*b ≤ 0
def Fits3 (q c m p n b : ℝ) : Prop := Valid q c m p n b ∧ p ≤ b ∧ 5*m+3*p+n+4*b ≤ 0

theorem row0 :
    Fits1 1 (-0.100) 0.780 (-0.169) (-0.569) (-0.589) := by
  norm_num [Fits1,Valid,Line,Quad,min_def]

theorem row1 :
    Fits1 1.30 (-0.100) 0.60 0.431 (-0.475) (-0.589) := by
  norm_num [Fits1,Valid,Line,Quad,min_def]

theorem row2 :
    Fits1 1.30 0.08 0.820 (-0.403) (-0.484) (-0.593) ∧
    Fits2 1.30 0.08 0.820 (-0.403) (-0.484) (-0.593) := by
  norm_num [Fits1,Fits2,Valid,Line,Quad,min_def]

theorem row3 :
    Fits1 1.65 0.08 0.776 (-0.105) (-0.536) (-0.545) := by
  norm_num [Fits1,Valid,Line,Quad,min_def]

theorem row4 :
    Fits2 1 0.08 0.680 (-0.433) (-0.113) (-0.593) := by
  norm_num [Fits2,Valid,Line,Quad,min_def]

theorem row5 :
    Fits2 1.30 0.20 0.950 (-0.882) (-0.452) (-0.558) := by
  norm_num [Fits2,Valid,Line,Quad,min_def]

theorem row6 :
    Fits2 1.65 0.20 0.900 (-0.791) (-0.515) (-0.515) ∧
    Fits3 1.65 0.20 0.900 (-0.791) (-0.515) (-0.515) := by
  norm_num [Fits2,Fits3,Valid,Line,Quad,min_def]

theorem row7 :
    Fits3 1 0.20 0.900 (-0.859) (-0.059) (-0.558) := by
  norm_num [Fits3,Valid,Line,Quad,min_def]

#print axioms row0
#print axioms row1
#print axioms row2
#print axioms row3
#print axioms row4
#print axioms row5
#print axioms row6
#print axioms row7
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Six
end
end
