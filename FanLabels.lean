module
public import TritCubeLabels

/-! Address coordinates for a fixed count, allowing any number of complete turns. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan

abbrev Item := ℕ × List Bool

def turns (l t : ℕ) (a : Item) :=
  (num a.2 + (3^l - 1) - code l t a.1) / 3^l

def spot (l t : ℕ) (a : Item) :=
  code l t a.1 + turns l t a * 3^l - num a.2

def sound (t : ℕ) (a : Item) := good a.1 a.2 ∧ a.2.length = t

#print axioms turns
end CollatzLocal.TritCube.Path.Fan
end
