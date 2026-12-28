module
public import D37MeanLink
public import D37MeanPay
public import D37MeanPin091
import D37MeanJoin099
import D37MeanRun098
import D37MeanRun097
import D37MeanRun096
import D37MeanRun095
import D37MeanRun094
import D37MeanRun093
import D37MeanRun092
import D37MeanRun091
import D37MeanDay098
import D37MeanDay097
import D37MeanDay096
import D37MeanDay095
import D37MeanDay094
import D37MeanDay093
import D37MeanDay092
import D37MeanDay091

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem ok98 : Sale (actual 98) 98 := by
  rw [run98 (seen99)]
  exact sales98

private theorem ok97 : Sale (actual 97) 97 := by
  rw [run97 (run98 (seen99))]
  exact sales97

private theorem ok96 : Sale (actual 96) 96 := by
  rw [run96 (run97 (run98 (seen99)))]
  exact sales96

private theorem ok95 : Sale (actual 95) 95 := by
  rw [run95 (run96 (run97 (run98 (seen99))))]
  exact sales95

private theorem ok94 : Sale (actual 94) 94 := by
  rw [run94 (run95 (run96 (run97 (run98 (seen99)))))]
  exact sales94

private theorem ok93 : Sale (actual 93) 93 := by
  rw [run93 (run94 (run95 (run96 (run97 (run98 (seen99))))))]
  exact sales93

private theorem ok92 : Sale (actual 92) 92 := by
  rw [run92 (run93 (run94 (run95 (run96 (run97 (run98 (seen99)))))))]
  exact sales92

private theorem ok91 : Sale (actual 91) 91 := by
  rw [run91 (run92 (run93 (run94 (run95 (run96 (run97 (run98 (seen99))))))))]
  exact sales91

theorem seen91 : actual 91 = row91 := run91 (run92 (run93 (run94 (run95 (run96 (run97 (run98 (seen99))))))))
#print axioms seen91

theorem bookend91 (t : Nat) (hl : 91 ≤ t) (hu : t ≤ 98) : Sale (actual t) t := by
  by_cases h91 : t = 91
  · subst t; exact ok91
  by_cases h92 : t = 92
  · subst t; exact ok92
  by_cases h93 : t = 93
  · subst t; exact ok93
  by_cases h94 : t = 94
  · subst t; exact ok94
  by_cases h95 : t = 95
  · subst t; exact ok95
  by_cases h96 : t = 96
  · subst t; exact ok96
  by_cases h97 : t = 97
  · subst t; exact ok97
  have ht : t=98 := by omega
  subst t
  exact ok98
#print axioms bookend91
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
