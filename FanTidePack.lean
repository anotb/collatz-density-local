module
public import FanTidePackGuard
public import FanTidePackProof10
public import FanTidePackProof11
public import FanTidePackProof20
public import FanTidePackProof30
public import FanTidePackProof31

/-! Five signed moment envelopes, including every earlier date. -/
public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack

theorem bound1 (up : Bool) (t : ℕ) (ht : t≤71) (x : ℕ) (hx : x%3≠0) :
    logical 16 (params 1 up) t x ≤ peak1 up t :=
  bounds1 Raw.paid10 Raw.paid11 up t ht x hx

theorem bound2 (t : ℕ) (ht : t≤71) (x : ℕ) (hx : x%3≠0) :
    logical 13 (params 2 false) t x ≤ peak2 t :=
  bounds2 Raw.paid20 t ht x hx

theorem bound3 (up : Bool) (t : ℕ) (ht : t≤71) (x : ℕ) (hx : x%3≠0) :
    logical 13 (params 3 up) t x ≤ peak3 up t :=
  bounds3 Raw.paid30 Raw.paid31 up t ht x hx

theorem bound1plus (x : ℕ) (hx : x%3≠0) : logical 16 (params 1 true) 71 x ≤ 612566742 :=
  (bound1 true 71 le_rfl x hx).trans_eq last1.2

theorem bound1minus (x : ℕ) (hx : x%3≠0) : logical 16 (params 1 false) 71 x ≤ 472320621 :=
  (bound1 false 71 le_rfl x hx).trans_eq last1.1

theorem bound2minus (x : ℕ) (hx : x%3≠0) : logical 13 (params 2 false) 71 x ≤ 468398408 :=
  (bound2 71 le_rfl x hx).trans_eq last2

theorem bound3plus (x : ℕ) (hx : x%3≠0) : logical 13 (params 3 true) 71 x ≤ 548954020 :=
  (bound3 true 71 le_rfl x hx).trans_eq last3.2

theorem bound3minus (x : ℕ) (hx : x%3≠0) : logical 13 (params 3 false) 71 x ≤ 530038084 :=
  (bound3 false 71 le_rfl x hx).trans_eq last3.1

#print axioms bound1
#print axioms bound2
#print axioms bound3
#print axioms bound1plus
#print axioms bound1minus
#print axioms bound2minus
#print axioms bound3plus
#print axioms bound3minus
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
end
