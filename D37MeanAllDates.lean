module
public import D37MeanPay
import D37MeanJoin131
import D37MeanJoin123
import D37MeanJoin115
import D37MeanJoin107
import D37MeanJoin099
import D37MeanJoin091
import D37MeanJoin083
import D37MeanJoin075
import D37MeanJoin067

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport

theorem all_dates (t : Nat) (hl : 67 ≤ t) (hu : t ≤ 138) : Sale (actual t) t := by
  by_cases h67 : t ≤ 74
  · exact bookend67 t (by omega) h67
  by_cases h75 : t ≤ 82
  · exact bookend75 t (by omega) h75
  by_cases h83 : t ≤ 90
  · exact bookend83 t (by omega) h83
  by_cases h91 : t ≤ 98
  · exact bookend91 t (by omega) h91
  by_cases h99 : t ≤ 106
  · exact bookend99 t (by omega) h99
  by_cases h107 : t ≤ 114
  · exact bookend107 t (by omega) h107
  by_cases h115 : t ≤ 122
  · exact bookend115 t (by omega) h115
  by_cases h123 : t ≤ 130
  · exact bookend123 t (by omega) h123
  exact bookend131 t (by omega) hu

#print axioms all_dates
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
