module
public import TritCubeTable
public import TritCubeHull

/-! The two prices for a vertex use opposite orientations of one mixture. -/
@[expose] public section
namespace CollatzLocal.TritCube

def orient (s : Bool) (i : Fin 8) : Fin 8 :=
  if s then ⟨flip i.val, (by decide +kernel : ∀ j : Fin 8, flip j.val < 8) i⟩ else i

theorem orient_flip (s : Bool) (i : Fin 8) : (orient (!s) i).val = flip (orient s i).val :=
  (by decide +kernel : ∀ a : Bool, ∀ b : Fin 8, (orient (!a) b).val = flip (orient a b).val) s i

noncomputable def fee (z : Fin 8) : ℝ := (price z.val : ℝ) / 10^12

structure Mix where
  w : Fin 8 → ℝ
  nn : ∀ i, 0 ≤ w i
  one : (∑ i, w i) = 1

noncomputable def gain (m : Mix) (s : Bool) : ℝ := ∑ i, m.w i * fee (orient s i)

#print axioms orient_flip
#print axioms gain
end CollatzLocal.TritCube
end
