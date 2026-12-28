module
public import D37MeanLink
public import D37MeanPay
public import D37MeanPin107
import D37MeanJoin115
import D37MeanRun114
import D37MeanRun113
import D37MeanRun112
import D37MeanRun111
import D37MeanRun110
import D37MeanRun109
import D37MeanRun108
import D37MeanRun107
import D37MeanDay114
import D37MeanDay113
import D37MeanDay112
import D37MeanDay111
import D37MeanDay110
import D37MeanDay109
import D37MeanDay108
import D37MeanDay107

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem ok114 : Sale (actual 114) 114 := by
  rw [run114 (seen115)]
  exact sales114

private theorem ok113 : Sale (actual 113) 113 := by
  rw [run113 (run114 (seen115))]
  exact sales113

private theorem ok112 : Sale (actual 112) 112 := by
  rw [run112 (run113 (run114 (seen115)))]
  exact sales112

private theorem ok111 : Sale (actual 111) 111 := by
  rw [run111 (run112 (run113 (run114 (seen115))))]
  exact sales111

private theorem ok110 : Sale (actual 110) 110 := by
  rw [run110 (run111 (run112 (run113 (run114 (seen115)))))]
  exact sales110

private theorem ok109 : Sale (actual 109) 109 := by
  rw [run109 (run110 (run111 (run112 (run113 (run114 (seen115))))))]
  exact sales109

private theorem ok108 : Sale (actual 108) 108 := by
  rw [run108 (run109 (run110 (run111 (run112 (run113 (run114 (seen115)))))))]
  exact sales108

private theorem ok107 : Sale (actual 107) 107 := by
  rw [run107 (run108 (run109 (run110 (run111 (run112 (run113 (run114 (seen115))))))))]
  exact sales107

theorem seen107 : actual 107 = row107 := run107 (run108 (run109 (run110 (run111 (run112 (run113 (run114 (seen115))))))))
#print axioms seen107

theorem bookend107 (t : Nat) (hl : 107 ≤ t) (hu : t ≤ 114) : Sale (actual t) t := by
  by_cases h107 : t = 107
  · subst t; exact ok107
  by_cases h108 : t = 108
  · subst t; exact ok108
  by_cases h109 : t = 109
  · subst t; exact ok109
  by_cases h110 : t = 110
  · subst t; exact ok110
  by_cases h111 : t = 111
  · subst t; exact ok111
  by_cases h112 : t = 112
  · subst t; exact ok112
  by_cases h113 : t = 113
  · subst t; exact ok113
  have ht : t=114 := by omega
  subst t
  exact ok114
#print axioms bookend107
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
