module

public import Level.FixedTime.Transfer

/-! # Clock intervals for the fine entrance and the terminal count -/

@[expose] public section
namespace CollatzLocal.Narrow

noncomputable def clockCenter (t : ℕ) : ℝ :=
  if 2 * 943393 ≤ t + 65013 ∧ t ≤ 2 * 943393 + 70854 then 1 else 0

noncomputable def clockWindow (K t : ℕ) : ℝ :=
  if 2 * K ≤ t + 70380 ∧ t ≤ 2 * K + 170000 then 1 else 0

end CollatzLocal.Narrow
end
