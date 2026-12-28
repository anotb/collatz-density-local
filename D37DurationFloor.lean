module
public import D37DurationAll
public import D37DurationSound

/-! The integer witnesses for both duration inequalities at every residue. -/
public section
namespace CollatzLocal.DurCheck
open Narrow.DensityRoute.Port.Source.Duration

theorem rows : IntegerRows (weight table) scale := integer_rows allRows

#print axioms rows
end CollatzLocal.DurCheck
end
