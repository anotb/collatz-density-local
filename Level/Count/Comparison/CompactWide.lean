module

public import Level.Count.Comparison.CompactMore

/-!
# Longer headers for three and four marked positions

An early row can devote more positions to the high part of its header.
The same recurrence covers all the units with fewer marked positions.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Compact
open CollatzLocal.Fold

set_option maxRecDepth 8192 in
theorem full185 : Header.Full 185 4 14 :=
  full_of_complete (by decide +kernel)

set_option maxRecDepth 16384 in
theorem full600 : Header.Full 600 3 14 :=
  full_of_complete (by decide +kernel)

end CollatzLocal.Narrow.Compact
end
