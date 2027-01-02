module
public import FanCore

/-! Iterated mask probabilities and their logarithmic error allocation. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Solo

def step (q : Kernel) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  q x false * f (move x false) + q x true * f (move x true)

def error (ρ h : ℝ) (n : ℕ) (δ : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < n then δ i * (2.20*ρ) else (2*(δ i)^2/h)*ρ^2

#print axioms step
#print axioms error
end CollatzLocal.TritCube.Path.Fan.Solo
end
end
