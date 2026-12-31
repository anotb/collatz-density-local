module
public import D37GraphWalk

/-! Integer certificates for two normal shifts. The moving law uses c.
Only the fee on the right uses the gain at d. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Slope29

structure Slope where
  c : Nat
  d : Nat
  g : Nat
  p : Nat
  width : Nat
  first : Nat
  last : Nat
  n : Nat
  code : Nat

def Slope.step (s : Slope) (i j : Nat) : Bool :=
  decide (1024*Normal.upper (j-s.c)*2^78 + s.p*2^80 ≤
    (1024-s.g)*Normal.lower j*2^78 + s.p*Graph.lower (Normal.gain s.d i))

def Slope.ok (s : Slope) : Bool :=
  decide (0 < s.g ∧ s.g < 1024 ∧ 0 < s.c ∧ s.c ≤ s.d ∧ 0 < s.p ∧
    s.first ≤ s.last ∧ s.last ≤ 15324) &&
  decide (1024*Normal.upper (s.first-s.c) ≤ (1024-s.g)*Normal.lower s.first) &&
  decide (s.g*s.width*2^104 + s.p*2^80*1024 ≤
    s.p*Graph.lower (Normal.gain s.d s.last)*1024) &&
  Graph.walk s.step s.last s.n s.first s.code

structure Slope.Valid (s : Slope) : Prop where
  pos : 0 < s.g
  unit : s.g < 1024
  shift : 0 < s.c
  order : s.c ≤ s.d
  fee : 0 < s.p
  ordered : s.first ≤ s.last
  end_lt : s.last < 15325
  initial : 1024*Normal.upper (s.first-s.c) ≤ (1024-s.g)*Normal.lower s.first
  finish : s.g*s.width*2^104 + s.p*2^80*1024 ≤
    s.p*Graph.lower (Normal.gain s.d s.last)*1024
  trace : Graph.Steps s.step s.first s.last

theorem Slope.valid {s : Slope} (h : s.ok = true) : s.Valid := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a,b,c,d,e,f,g⟩,h₀⟩,h₁⟩,h₂⟩ := h
  exact ⟨a,b,c,d,e,f,Nat.lt_succ_of_le g,h₀,h₁,Graph.steps_of_walk h₂⟩

theorem Slope.Valid.tail {s : Slope} {m : Nat} (h : s.Valid) (hm : m ≤ s.width) :
    s.g*m*2^104 + s.p*2^80*1024 ≤ s.p*Graph.lower (Normal.gain s.d s.last)*1024 :=
  Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ hm)) _) h.finish

#print axioms Slope.valid
#print axioms Slope.Valid.tail
end CollatzLocal.Narrow.DensityRoute.Port.Slope29
end
