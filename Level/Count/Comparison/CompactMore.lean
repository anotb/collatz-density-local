module

public import Level.Count.Comparison.Compact

/-!
# Completing the table of short representatives

The same 35 positions used by the nine-mark word suffice at weights ten
through thirteen.  Each of these four searches examines at most two high
marks before handing the remaining positions to the unrestricted mask.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Compact

set_option maxRecDepth 4096 in
theorem bounded10 : Bounded 10 22000000000 :=
  bounded_of_complete (d := 35) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem bounded11 : Bounded 11 22000000000 :=
  bounded_of_complete (d := 35) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem bounded12 : Bounded 12 22000000000 :=
  bounded_of_complete (d := 35) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
theorem bounded13 : Bounded 13 22000000000 :=
  bounded_of_complete (d := 35) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)

theorem bounded9to13 {r : ℕ} (hr : 9 ≤ r) (hr' : r ≤ 13) : Bounded r 22000000000 := by
  have h : r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact bounded9
  · exact bounded10
  · exact bounded11
  · exact bounded12
  · exact bounded13

set_option maxRecDepth 8192 in
/-- The five-mark case needs no numerator restriction. -/
theorem full91 : Fold.Header.Full 91 5 14 :=
  full_of_complete (by decide +kernel)

end CollatzLocal.Narrow.Compact
end
