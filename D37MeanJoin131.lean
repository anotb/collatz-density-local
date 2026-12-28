module
public import D37MeanLink
public import D37MeanPay
public import D37MeanPin131
import D37MeanJoin140
import D37MeanRun138
import D37MeanRun137
import D37MeanRun136
import D37MeanRun135
import D37MeanRun134
import D37MeanRun133
import D37MeanRun132
import D37MeanRun131
import D37MeanDay138
import D37MeanDay137
import D37MeanDay136
import D37MeanDay135
import D37MeanDay134
import D37MeanDay133
import D37MeanDay132
import D37MeanDay131

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem ok138 : Sale (actual 138) 138 := by
  rw [run138 (seen140)]
  exact sales138

private theorem ok137 : Sale (actual 137) 137 := by
  rw [run137 (run138 (seen140))]
  exact sales137

private theorem ok136 : Sale (actual 136) 136 := by
  rw [run136 (run137 (run138 (seen140)))]
  exact sales136

private theorem ok135 : Sale (actual 135) 135 := by
  rw [run135 (run136 (run137 (run138 (seen140))))]
  exact sales135

private theorem ok134 : Sale (actual 134) 134 := by
  rw [run134 (run135 (run136 (run137 (run138 (seen140)))))]
  exact sales134

private theorem ok133 : Sale (actual 133) 133 := by
  rw [run133 (run134 (run135 (run136 (run137 (run138 (seen140))))))]
  exact sales133

private theorem ok132 : Sale (actual 132) 132 := by
  rw [run132 (run133 (run134 (run135 (run136 (run137 (run138 (seen140)))))))]
  exact sales132

private theorem ok131 : Sale (actual 131) 131 := by
  rw [run131 (run132 (run133 (run134 (run135 (run136 (run137 (run138 (seen140))))))))]
  exact sales131

theorem seen131 : actual 131 = row131 := run131 (run132 (run133 (run134 (run135 (run136 (run137 (run138 (seen140))))))))
#print axioms seen131

theorem bookend131 (t : Nat) (hl : 131 ≤ t) (hu : t ≤ 138) : Sale (actual t) t := by
  by_cases h131 : t = 131
  · subst t; exact ok131
  by_cases h132 : t = 132
  · subst t; exact ok132
  by_cases h133 : t = 133
  · subst t; exact ok133
  by_cases h134 : t = 134
  · subst t; exact ok134
  by_cases h135 : t = 135
  · subst t; exact ok135
  by_cases h136 : t = 136
  · subst t; exact ok136
  by_cases h137 : t = 137
  · subst t; exact ok137
  have ht : t=138 := by omega
  subst t
  exact ok138
#print axioms bookend131
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
