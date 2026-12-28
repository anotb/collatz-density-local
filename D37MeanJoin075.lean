module
public import D37MeanLink
public import D37MeanPay
public import D37MeanPin075
import D37MeanJoin083
import D37MeanRun082
import D37MeanRun081
import D37MeanRun080
import D37MeanRun079
import D37MeanRun078
import D37MeanRun077
import D37MeanRun076
import D37MeanRun075
import D37MeanDay082
import D37MeanDay081
import D37MeanDay080
import D37MeanDay079
import D37MeanDay078
import D37MeanDay077
import D37MeanDay076
import D37MeanDay075

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem ok82 : Sale (actual 82) 82 := by
  rw [run82 (seen83)]
  exact sales82

private theorem ok81 : Sale (actual 81) 81 := by
  rw [run81 (run82 (seen83))]
  exact sales81

private theorem ok80 : Sale (actual 80) 80 := by
  rw [run80 (run81 (run82 (seen83)))]
  exact sales80

private theorem ok79 : Sale (actual 79) 79 := by
  rw [run79 (run80 (run81 (run82 (seen83))))]
  exact sales79

private theorem ok78 : Sale (actual 78) 78 := by
  rw [run78 (run79 (run80 (run81 (run82 (seen83)))))]
  exact sales78

private theorem ok77 : Sale (actual 77) 77 := by
  rw [run77 (run78 (run79 (run80 (run81 (run82 (seen83))))))]
  exact sales77

private theorem ok76 : Sale (actual 76) 76 := by
  rw [run76 (run77 (run78 (run79 (run80 (run81 (run82 (seen83)))))))]
  exact sales76

private theorem ok75 : Sale (actual 75) 75 := by
  rw [run75 (run76 (run77 (run78 (run79 (run80 (run81 (run82 (seen83))))))))]
  exact sales75

theorem seen75 : actual 75 = row75 := run75 (run76 (run77 (run78 (run79 (run80 (run81 (run82 (seen83))))))))
#print axioms seen75

theorem bookend75 (t : Nat) (hl : 75 ≤ t) (hu : t ≤ 82) : Sale (actual t) t := by
  by_cases h75 : t = 75
  · subst t; exact ok75
  by_cases h76 : t = 76
  · subst t; exact ok76
  by_cases h77 : t = 77
  · subst t; exact ok77
  by_cases h78 : t = 78
  · subst t; exact ok78
  by_cases h79 : t = 79
  · subst t; exact ok79
  by_cases h80 : t = 80
  · subst t; exact ok80
  by_cases h81 : t = 81
  · subst t; exact ok81
  have ht : t=82 := by omega
  subst t
  exact ok82
#print axioms bookend75
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
