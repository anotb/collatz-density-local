module
public import D37MeanLink
public import D37MeanPay
public import D37MeanPin115
import D37MeanJoin123
import D37MeanRun122
import D37MeanRun121
import D37MeanRun120
import D37MeanRun119
import D37MeanRun118
import D37MeanRun117
import D37MeanRun116
import D37MeanRun115
import D37MeanDay122
import D37MeanDay121
import D37MeanDay120
import D37MeanDay119
import D37MeanDay118
import D37MeanDay117
import D37MeanDay116
import D37MeanDay115

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem ok122 : Sale (actual 122) 122 := by
  rw [run122 (seen123)]
  exact sales122

private theorem ok121 : Sale (actual 121) 121 := by
  rw [run121 (run122 (seen123))]
  exact sales121

private theorem ok120 : Sale (actual 120) 120 := by
  rw [run120 (run121 (run122 (seen123)))]
  exact sales120

private theorem ok119 : Sale (actual 119) 119 := by
  rw [run119 (run120 (run121 (run122 (seen123))))]
  exact sales119

private theorem ok118 : Sale (actual 118) 118 := by
  rw [run118 (run119 (run120 (run121 (run122 (seen123)))))]
  exact sales118

private theorem ok117 : Sale (actual 117) 117 := by
  rw [run117 (run118 (run119 (run120 (run121 (run122 (seen123))))))]
  exact sales117

private theorem ok116 : Sale (actual 116) 116 := by
  rw [run116 (run117 (run118 (run119 (run120 (run121 (run122 (seen123)))))))]
  exact sales116

private theorem ok115 : Sale (actual 115) 115 := by
  rw [run115 (run116 (run117 (run118 (run119 (run120 (run121 (run122 (seen123))))))))]
  exact sales115

theorem seen115 : actual 115 = row115 := run115 (run116 (run117 (run118 (run119 (run120 (run121 (run122 (seen123))))))))
#print axioms seen115

theorem bookend115 (t : Nat) (hl : 115 ≤ t) (hu : t ≤ 122) : Sale (actual t) t := by
  by_cases h115 : t = 115
  · subst t; exact ok115
  by_cases h116 : t = 116
  · subst t; exact ok116
  by_cases h117 : t = 117
  · subst t; exact ok117
  by_cases h118 : t = 118
  · subst t; exact ok118
  by_cases h119 : t = 119
  · subst t; exact ok119
  by_cases h120 : t = 120
  · subst t; exact ok120
  by_cases h121 : t = 121
  · subst t; exact ok121
  have ht : t=122 := by omega
  subst t
  exact ok122
#print axioms bookend115
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
