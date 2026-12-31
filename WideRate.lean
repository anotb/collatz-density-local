module
public import PlusRows

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide
set_option exponentiation.threshold 5000

def rate : Prices 115 127 where
  a := 76501058
  b := 206874221
  d := 387518636
  small := by decide +kernel
  rise := by decide +kernel
  one := by decide +kernel
  two := by decide +kernel

theorem cost : 8192^115 * 59^127 * 16^115 ≤ 2^2520 * (3:Nat)^115 :=
  by decide +kernel

theorem entrance : (134217727:Nat)^127 ≤ 2^1238 * 156604^127 :=
  by decide +kernel

#print axioms rate
#print axioms cost
#print axioms entrance
end CollatzLocal.Narrow.RangePlus.Wide
end
