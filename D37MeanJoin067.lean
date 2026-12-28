module
public import D37MeanLink
public import D37MeanPay
public import D37MeanPin067
import D37MeanJoin075
import D37MeanRun074
import D37MeanRun073
import D37MeanRun072
import D37MeanRun071
import D37MeanRun070
import D37MeanRun069
import D37MeanRun068
import D37MeanRun067
import D37MeanDay074
import D37MeanDay073
import D37MeanDay072
import D37MeanDay071
import D37MeanDay070
import D37MeanDay069
import D37MeanDay068
import D37MeanDay067

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem ok74 : Sale (actual 74) 74 := by
  rw [run74 (seen75)]
  exact sales74

private theorem ok73 : Sale (actual 73) 73 := by
  rw [run73 (run74 (seen75))]
  exact sales73

private theorem ok72 : Sale (actual 72) 72 := by
  rw [run72 (run73 (run74 (seen75)))]
  exact sales72

private theorem ok71 : Sale (actual 71) 71 := by
  rw [run71 (run72 (run73 (run74 (seen75))))]
  exact sales71

private theorem ok70 : Sale (actual 70) 70 := by
  rw [run70 (run71 (run72 (run73 (run74 (seen75)))))]
  exact sales70

private theorem ok69 : Sale (actual 69) 69 := by
  rw [run69 (run70 (run71 (run72 (run73 (run74 (seen75))))))]
  exact sales69

private theorem ok68 : Sale (actual 68) 68 := by
  rw [run68 (run69 (run70 (run71 (run72 (run73 (run74 (seen75)))))))]
  exact sales68

private theorem ok67 : Sale (actual 67) 67 := by
  rw [run67 (run68 (run69 (run70 (run71 (run72 (run73 (run74 (seen75))))))))]
  exact sales67

theorem seen67 : actual 67 = row67 := run67 (run68 (run69 (run70 (run71 (run72 (run73 (run74 (seen75))))))))
#print axioms seen67

theorem bookend67 (t : Nat) (hl : 67 ≤ t) (hu : t ≤ 74) : Sale (actual t) t := by
  by_cases h67 : t = 67
  · subst t; exact ok67
  by_cases h68 : t = 68
  · subst t; exact ok68
  by_cases h69 : t = 69
  · subst t; exact ok69
  by_cases h70 : t = 70
  · subst t; exact ok70
  by_cases h71 : t = 71
  · subst t; exact ok71
  by_cases h72 : t = 72
  · subst t; exact ok72
  by_cases h73 : t = 73
  · subst t; exact ok73
  have ht : t=74 := by omega
  subst t
  exact ok74
#print axioms bookend67
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
