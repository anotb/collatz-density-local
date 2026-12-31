module
public import D37Wall29Count
public import D37Slope29Pair

/-! A terminal window using two marked rows followed by two correction rows. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real
open scoped Pointwise
set_option maxHeartbeats 1600000

variable {e r c z a' ζ o b l : ℕ} {S : Finset ℕ}

theorem corrected64 (h : HeaderInput e r c)
    (d : Correction z a' ζ o b l S) (hb : b ≤ 64) (hl : 6*c+26 < l) :
    Gauss.Expands (Gauss.shift (1359/512)) (range (2^64))
      (fun x y => (y:ℤ)-x ∈ corrected 64 b o c S (twice (rows 64 e r c))) :=
  corrected_of_radius (by decide) h Slope29.pair64 d hb hl

theorem corrected64_strong (h : HeaderInput e r c)
    (d : Correction z a' ζ o b l S) (hb : b ≤ 64) (hl : 6*c+26 < l) :
    Gauss.Expands (Gauss.shift (1360/512)) (range (2^64))
      (fun x y => (y:ℤ)-x ∈ corrected 64 b o c S (twice (rows 64 e r c))) :=
  corrected_of_radius (by decide) h Slope29.pair64_strong d hb hl

#print axioms corrected64
#print axioms corrected64_strong
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
