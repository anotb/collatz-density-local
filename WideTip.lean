module
public import WideW01
import all WideD0105

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide
open Pack CollatzLocal.Batch

theorem root : 134217727 ≤ 59 * (clean 19683 (full1 5) % base) := by
  decide +kernel

#print axioms root
end CollatzLocal.Narrow.RangePlus.Wide
end
