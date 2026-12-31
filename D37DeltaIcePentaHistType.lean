module
public import D37DeltaIcePentaType

/-! A bound for each of the two directed cuts, and a separate
bound for the size of the farthest class given the size at zero. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta

def f32 : ℕ → ℕ
  | 0 => 32
  | 1 => 26
  | 2 => 22
  | 3 => 19
  | 4 => 17
  | 5 => 16
  | 6 => 16
  | 7 => 13
  | 8 => 11
  | 9 => 10
  | 10 => 10
  | 11 => 8
  | 12 => 7
  | 13 => 7
  | 14 => 6
  | 15 => 6
  | 16 => 6
  | 17 => 4
  | 18 => 3
  | 19 => 3
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | _ => 0

def g32 : ℕ → ℕ
  | 0 => 32
  | 1 => 10
  | 2 => 6
  | 3 => 4
  | 4 => 4
  | 5 => 2
  | 6 => 2
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | _ => 0


def Shapes (a b c d : ℕ) : Prop :=
  0 < a ∧ a+b+c+d = 32 ∧ c+d ≤ f32 a ∧ d ≤ f32 (a+b) ∧ d ≤ g32 a

def Histogram (U : Fin 32 → ℕ) : Prop :=
  (∀ i, U i ≤ 3) ∧ Shapes (pop U 0) (pop U 1) (pop U 2) (pop U 3)

#print axioms Histogram
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
