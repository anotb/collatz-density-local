module
public import D37MeanLink
public import D37MeanPay
public import D37MeanPin083
import D37MeanJoin091
import D37MeanRun090
import D37MeanRun089
import D37MeanRun088
import D37MeanRun087
import D37MeanRun086
import D37MeanRun085
import D37MeanRun084
import D37MeanRun083
import D37MeanDay090
import D37MeanDay089
import D37MeanDay088
import D37MeanDay087
import D37MeanDay086
import D37MeanDay085
import D37MeanDay084
import D37MeanDay083

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem ok90 : Sale (actual 90) 90 := by
  rw [run90 (seen91)]
  exact sales90

private theorem ok89 : Sale (actual 89) 89 := by
  rw [run89 (run90 (seen91))]
  exact sales89

private theorem ok88 : Sale (actual 88) 88 := by
  rw [run88 (run89 (run90 (seen91)))]
  exact sales88

private theorem ok87 : Sale (actual 87) 87 := by
  rw [run87 (run88 (run89 (run90 (seen91))))]
  exact sales87

private theorem ok86 : Sale (actual 86) 86 := by
  rw [run86 (run87 (run88 (run89 (run90 (seen91)))))]
  exact sales86

private theorem ok85 : Sale (actual 85) 85 := by
  rw [run85 (run86 (run87 (run88 (run89 (run90 (seen91))))))]
  exact sales85

private theorem ok84 : Sale (actual 84) 84 := by
  rw [run84 (run85 (run86 (run87 (run88 (run89 (run90 (seen91)))))))]
  exact sales84

private theorem ok83 : Sale (actual 83) 83 := by
  rw [run83 (run84 (run85 (run86 (run87 (run88 (run89 (run90 (seen91))))))))]
  exact sales83

theorem seen83 : actual 83 = row83 := run83 (run84 (run85 (run86 (run87 (run88 (run89 (run90 (seen91))))))))
#print axioms seen83

theorem bookend83 (t : Nat) (hl : 83 ≤ t) (hu : t ≤ 90) : Sale (actual t) t := by
  by_cases h83 : t = 83
  · subst t; exact ok83
  by_cases h84 : t = 84
  · subst t; exact ok84
  by_cases h85 : t = 85
  · subst t; exact ok85
  by_cases h86 : t = 86
  · subst t; exact ok86
  by_cases h87 : t = 87
  · subst t; exact ok87
  by_cases h88 : t = 88
  · subst t; exact ok88
  by_cases h89 : t = 89
  · subst t; exact ok89
  have ht : t=90 := by omega
  subst t
  exact ok90
#print axioms bookend83
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
