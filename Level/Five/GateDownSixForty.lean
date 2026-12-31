module

public import Level.Five.GateDownRead

/-! The terminal ballot calculation. -/

@[expose] public section
namespace CollatzLocal.Descent

theorem strict_640 :
    2 * stock 27 43 640 * 10 ^ 14 ≤ 1298 * (2 * 27 - 43) * 2 ^ 640 := by
  rw [stock_eq (C := 2 ^ 652 - 1) (by decide) (by decide +kernel)]
  decide +kernel

#print axioms strict_640

end CollatzLocal.Descent
end
