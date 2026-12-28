module
public import D37CarryRates
public import D37CarryRead
public import D37CarryAll
public import D37CarryBank

/-! All upper and correction rows of the 57-position header. -/
public section
namespace CollatzLocal.CarryCheck
open Narrow.DensityRoute.Port

theorem table : Header.Five.Table := table_of_data bank fees paid routing

theorem terminal : Header.Terminal := Header.Five.terminal table

#print axioms table
#print axioms terminal
end CollatzLocal.CarryCheck
end
