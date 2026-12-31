module
public import D37NormalWalk
public import D37GraphPowerProof
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Graph
open Normal (gain)
set_option exponentiation.threshold 65536

def walk (test : Nat → Nat → Bool) (last : Nat) : Nat → Nat → Nat → Bool
  | 0, i, _ => decide (i = last)
  | n+1, i, z =>
    let j := z % 16384
    decide (i < j) && decide (j ≤ 15324) && test i j && walk test last n j (z >>> 14)

inductive Steps (test : Nat → Nat → Bool) : Nat → Nat → Prop where
  | done (i) : Steps test i i
  | cons {i j t} : i < j → j ≤ 15324 → test i j = true → Steps test j t → Steps test i t

theorem steps_of_walk {test : Nat → Nat → Bool} {last n i z : Nat}
    (e : walk test last n i z = true) : Steps test i last := by
  induction n generalizing i z with
  | zero =>
    simp only [walk, decide_eq_true_eq] at e
    exact e ▸ .done i
  | succ n ih =>
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at e
    exact .cons e.1.1.1 e.1.1.2 e.1.2 (ih e.2)

structure Slope where
  c : Nat
  g : Nat
  p : Nat
  width : Nat
  first : Nat
  last : Nat
  n : Nat
  code : Nat

def Slope.step (s : Slope) (i j : Nat) : Bool :=
  decide (1024*Normal.upper (j-s.c) * 2^78 + s.p*2^80 ≤
      (1024-s.g)*Normal.lower j * 2^78 + s.p*lower (gain s.c i))

def Slope.ok (s : Slope) : Bool :=
  decide (0 < s.g ∧ s.g < 1024 ∧ 0 < s.c ∧ 0 < s.p ∧ s.first ≤ s.last ∧ s.last ≤ 15324) &&
  decide (1024*Normal.upper (s.first-s.c) ≤ (1024-s.g)*Normal.lower s.first) &&
  decide (s.g*s.width*2^104 + s.p*2^80*1024 ≤ s.p*lower (gain s.c s.last)*1024) &&
  walk s.step s.last s.n s.first s.code

theorem Slope.transport {s : Slope} {a b : Nat}
    (h : Steps s.step a b) (ha : Normal.Walk s.c s.g s.p a) :
    Normal.Walk s.c s.g s.p b := by
  induction h with
  | done => exact ha
  | @cons i j t hij hj e _ ih =>
    apply ih
    exact Normal.Walk.step ha j (lower (gain s.c i)) (Nat.le_of_lt hij) (by omega)
      (lower_spec _) (of_decide_eq_true e)

theorem Slope.support {s : Slope} {m : Nat} (h : s.ok = true) (hm : m ≤ s.width) :
    Normal.Supported s.c s.g s.p m := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  have hi : s.first < 15325 :=
    Nat.lt_succ_of_le (Nat.le_trans h.1.1.1.2.2.2.2.1 h.1.1.1.2.2.2.2.2)
  have a := Normal.Walk.start s.first hi h.1.1.2 (C := s.c) (g := s.g) (p := s.p)
  refine ⟨s.last, lower (gain s.c s.last), transport (steps_of_walk h.2) a,
    lower_spec _, ?_⟩
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ hm)) _) h.1.2

structure Line where
  c : Nat
  r : Nat
  x : Nat
  y : Nat
  dx : Nat
  dy : Nat
  n : Nat
  code : Nat

def tolerance : Nat := 17592186044416
def Line.step (s : Line) (i j : Nat) : Bool :=
  decide (s.dx * Normal.upper j + s.x*s.dy ≤
          s.y*s.dx + (lower (gain s.c i / s.r)+tolerance)*s.dy)
def Line.ok (s : Line) : Bool :=
  decide (0 < s.dx ∧ 0 < s.c ∧ 0 < s.r) &&
  decide (s.dx * Normal.upper 0 + s.x*s.dy ≤ s.y*s.dx + (R+tolerance)*s.dy) &&
  walk s.step 7200 s.n 0 s.code
def Line.cost (s : Line) (w : Nat) : Nat :=
  s.y + (s.dy*(upper w + tolerance - s.x) + s.dx - 1) / s.dx + 1

theorem Line.trace {s : Line} (h : s.ok = true) : Steps s.step 0 7200 := by
  simp only [ok,Bool.and_eq_true] at h
  exact steps_of_walk h.2

def span (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (lo+n) && span f lo n

theorem span_each {f : Nat → Bool} {lo n i : Nat} (ok : span f lo n = true)
    (a : lo ≤ i) (b : i < lo+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at ok
    by_cases e : i = lo+n
    · rw [e]; exact ok.1
    exact ih ok.2 (by omega)

#print axioms Line.trace
#print axioms Slope.support
#print axioms span_each
end CollatzLocal.Narrow.DensityRoute.Port.Graph
end

