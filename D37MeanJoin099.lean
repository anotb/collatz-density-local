module
public import D37MeanLink
public import D37MeanPay
public import D37MeanPin099
import D37MeanJoin107
import D37MeanRun106
import D37MeanRun105
import D37MeanRun104
import D37MeanRun103
import D37MeanRun102
import D37MeanRun101
import D37MeanRun100
import D37MeanRun099
import D37MeanDay106
import D37MeanDay105
import D37MeanDay104
import D37MeanDay103
import D37MeanDay102
import D37MeanDay101
import D37MeanDay100
import D37MeanDay099

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem ok106 : Sale (actual 106) 106 := by
  rw [run106 (seen107)]
  exact sales106

private theorem ok105 : Sale (actual 105) 105 := by
  rw [run105 (run106 (seen107))]
  exact sales105

private theorem ok104 : Sale (actual 104) 104 := by
  rw [run104 (run105 (run106 (seen107)))]
  exact sales104

private theorem ok103 : Sale (actual 103) 103 := by
  rw [run103 (run104 (run105 (run106 (seen107))))]
  exact sales103

private theorem ok102 : Sale (actual 102) 102 := by
  rw [run102 (run103 (run104 (run105 (run106 (seen107)))))]
  exact sales102

private theorem ok101 : Sale (actual 101) 101 := by
  rw [run101 (run102 (run103 (run104 (run105 (run106 (seen107))))))]
  exact sales101

private theorem ok100 : Sale (actual 100) 100 := by
  rw [run100 (run101 (run102 (run103 (run104 (run105 (run106 (seen107)))))))]
  exact sales100

private theorem ok99 : Sale (actual 99) 99 := by
  rw [run99 (run100 (run101 (run102 (run103 (run104 (run105 (run106 (seen107))))))))]
  exact sales99

theorem seen99 : actual 99 = row99 := run99 (run100 (run101 (run102 (run103 (run104 (run105 (run106 (seen107))))))))
#print axioms seen99

theorem bookend99 (t : Nat) (hl : 99 ≤ t) (hu : t ≤ 106) : Sale (actual t) t := by
  by_cases h99 : t = 99
  · subst t; exact ok99
  by_cases h100 : t = 100
  · subst t; exact ok100
  by_cases h101 : t = 101
  · subst t; exact ok101
  by_cases h102 : t = 102
  · subst t; exact ok102
  by_cases h103 : t = 103
  · subst t; exact ok103
  by_cases h104 : t = 104
  · subst t; exact ok104
  by_cases h105 : t = 105
  · subst t; exact ok105
  have ht : t=106 := by omega
  subst t
  exact ok106
#print axioms bookend99
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
