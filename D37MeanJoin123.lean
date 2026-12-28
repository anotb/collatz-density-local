module
public import D37MeanLink
public import D37MeanPay
public import D37MeanPin123
import D37MeanJoin131
import D37MeanRun130
import D37MeanRun129
import D37MeanRun128
import D37MeanRun127
import D37MeanRun126
import D37MeanRun125
import D37MeanRun124
import D37MeanRun123
import D37MeanDay130
import D37MeanDay129
import D37MeanDay128
import D37MeanDay127
import D37MeanDay126
import D37MeanDay125
import D37MeanDay124
import D37MeanDay123

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem ok130 : Sale (actual 130) 130 := by
  rw [run130 (seen131)]
  exact sales130

private theorem ok129 : Sale (actual 129) 129 := by
  rw [run129 (run130 (seen131))]
  exact sales129

private theorem ok128 : Sale (actual 128) 128 := by
  rw [run128 (run129 (run130 (seen131)))]
  exact sales128

private theorem ok127 : Sale (actual 127) 127 := by
  rw [run127 (run128 (run129 (run130 (seen131))))]
  exact sales127

private theorem ok126 : Sale (actual 126) 126 := by
  rw [run126 (run127 (run128 (run129 (run130 (seen131)))))]
  exact sales126

private theorem ok125 : Sale (actual 125) 125 := by
  rw [run125 (run126 (run127 (run128 (run129 (run130 (seen131))))))]
  exact sales125

private theorem ok124 : Sale (actual 124) 124 := by
  rw [run124 (run125 (run126 (run127 (run128 (run129 (run130 (seen131)))))))]
  exact sales124

private theorem ok123 : Sale (actual 123) 123 := by
  rw [run123 (run124 (run125 (run126 (run127 (run128 (run129 (run130 (seen131))))))))]
  exact sales123

theorem seen123 : actual 123 = row123 := run123 (run124 (run125 (run126 (run127 (run128 (run129 (run130 (seen131))))))))
#print axioms seen123

theorem bookend123 (t : Nat) (hl : 123 ≤ t) (hu : t ≤ 130) : Sale (actual t) t := by
  by_cases h123 : t = 123
  · subst t; exact ok123
  by_cases h124 : t = 124
  · subst t; exact ok124
  by_cases h125 : t = 125
  · subst t; exact ok125
  by_cases h126 : t = 126
  · subst t; exact ok126
  by_cases h127 : t = 127
  · subst t; exact ok127
  by_cases h128 : t = 128
  · subst t; exact ok128
  by_cases h129 : t = 129
  · subst t; exact ok129
  have ht : t=130 := by omega
  subst t
  exact ok130
#print axioms bookend123
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
