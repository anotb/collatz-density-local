module

public import Level.Count.Delay.DelayedShortCost
public import Level.Count.Arc.ArcNatural

/-!
# Natural-number evaluation of the endpoint recurrence

Write each integer as a difference of two naturals. The two parts need
not be disjoint. In particular, division adjusts the negative part by
one unit before taking the ordinary natural quotient of the numerator.
This lets the kernel evaluate all field operations with natural arithmetic.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short.Fast
open ArcInteger

structure Diff where
  pos : ℕ
  neg : ℕ

namespace Diff

def z (a : Diff) : ℤ := (a.pos : ℤ) - a.neg
def plus (a b : Diff) : Diff := ⟨a.pos + b.pos, a.neg + b.neg⟩
def minus (a b : Diff) : Diff := ⟨a.pos + b.neg, a.neg + b.pos⟩
def mul (a b : Diff) : Diff :=
  ⟨a.pos * b.pos + a.neg * b.neg, a.neg * b.pos + a.pos * b.neg⟩
def times (a : Diff) (b : ℕ) : Diff := ⟨b * a.pos, b * a.neg⟩
def quot (a : Diff) (d : ℕ) : Diff :=
  ⟨(a.pos + (d - a.neg % d)) / d, a.neg / d + 1⟩
def size (a : Diff) : ℕ := (a.pos - a.neg) + (a.neg - a.pos)

theorem plus_z (a b : Diff) : (a.plus b).z = a.z + b.z := by
  simp only [plus, z, Nat.cast_add]
  ring

theorem minus_z (a b : Diff) : (a.minus b).z = a.z - b.z := by
  simp only [minus, z, Nat.cast_add]
  ring

theorem mul_z (a b : Diff) : (a.mul b).z = a.z * b.z := by
  simp only [mul, z, Nat.cast_add, Nat.cast_mul]
  ring

theorem times_z (a : Diff) (b : ℕ) : (a.times b).z = b * a.z := by
  simp only [times, z, Nat.cast_mul, mul_sub]

theorem quot_z (a : Diff) (d : ℕ) (hd : 0 < d) :
    (a.quot d).z = a.z / d := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : ((a.pos + (d - a.neg % d) : ℕ) : ℤ) = a.z + ((a.neg / d + 1 : ℕ) : ℤ) * d := by
    have hm : (a.neg / d : ℕ) * (d : ℤ) + (a.neg % d : ℕ) = (a.neg : ℤ) := by
      exact_mod_cast Nat.div_add_mod' a.neg d
    rw [z, Nat.cast_add, Nat.cast_sub (Nat.mod_lt _ hd).le, Nat.cast_add, Nat.cast_one]
    linarith only [hm]
  change (((a.pos + (d - a.neg % d)) / d : ℕ) : ℤ) - ((a.neg / d + 1 : ℕ) : ℤ) = _
  rw [Int.natCast_ediv, h, Int.add_mul_ediv_right _ _ hd', add_sub_cancel_right]

theorem size_eq (a : Diff) : a.size = a.z.natAbs := by unfold size z; omega

end Diff

abbrev Dot := Column.Pair Diff

def decode (a : Dot) : Column.Pair ℤ := ⟨a.x.z, a.y.z⟩

def product (a b : Dot) : Dot :=
  ⟨(a.x.mul b.x).minus (a.y.mul b.y), (a.x.mul b.y).plus (a.y.mul b.x)⟩

theorem product_eq (a b : Dot) :
    decode (product a b) = Column.multiply (decode a) (decode b) := by
  simp only [decode, product, Diff.minus_z, Diff.plus_z, Diff.mul_z, Column.multiply]

/-- Reuse the biased phase table, undoing the bias only at the interface. -/
def phase (i l t k : ℕ) : Dot :=
  let z := Trace.exactPhase (i * 3 ^ k) (2 ^ (l + t + 1))
  ⟨⟨z.x, 2 ^ 49⟩, ⟨z.y, 2 ^ 49⟩⟩

theorem phase_eq (i l t k : ℕ) : decode (phase i l t k) = Short.phase i l t k := by
  have he := (phasePoint_ok (i * 3 ^ k) (2 ^ (l + t + 1))).bound (by positivity)
  have hb := Trace.box_phase (Complex.norm_exp_I_mul_ofReal _) he
  simp only [Column.Box, Trace.xy] at hb
  simp only [phase, decode, Diff.z, Trace.exactPhase_x, Trace.exactPhase_y,
    Column.code_cast hb.1, Column.code_cast hb.2, add_sub_cancel_left, Short.phase, Trace.xy]

def child (a b c : Dot) : Dot :=
  let v := product b c
  ⟨((a.x.times R48).plus v.x).quot (2 ^ 49), ((a.y.times R48).plus v.y).quot (2 ^ 49)⟩

theorem child_eq (a b c : Dot) :
    decode (child a b c) = Column.child (decode a) (decode b) (decode c) := by
  have he := product_eq b c
  have hx := congrArg Column.Pair.x he
  have hy := congrArg Column.Pair.y he
  simp only [decode] at hx hy
  simp only [decode, child, Diff.quot_z _ _ (show 0 < (2 : ℕ) ^ 49 by decide),
    Diff.plus_z, Diff.times_z, hx, hy, Column.child, Column.roundedComponent,
    R48, Nat.cast_pow, Nat.cast_ofNat]

def magnitude (a : Dot) : ℕ :=
  Radial.radius (max a.x.size a.y.size) (min a.x.size a.y.size)

theorem magnitude_eq (a : Dot) : magnitude a = Column.length (decode a) := by
  simp only [magnitude, Diff.size_eq, Column.length, Column.ordered, decode]

structure Node where
  lo : Dot
  hi : Dot
  err : ℕ

def state (a : Node) : State := ⟨decode a.lo, decode a.hi, a.err⟩

def radius (a : Node) := max (magnitude a.lo) (magnitude a.hi)
def gap (a : Node) := magnitude ⟨a.hi.x.minus a.lo.x, a.hi.y.minus a.lo.y⟩

theorem radius_eq (a : Node) : radius a = Short.radius (state a) := by
  simp only [radius, magnitude_eq, Short.radius, state]

theorem gap_eq (a : Node) : gap a = Short.gap (state a) := by
  simp only [gap, magnitude_eq, decode, Diff.minus_z, Short.gap, state]

def step (i l t j : ℕ) (a b : Node) : Node :=
  let k := j - 1
  ⟨child a.lo b.lo (phase i l t k), child a.hi b.hi (phase (i + 1) l t k),
    (a.err + b.err + chord (44 * 3 ^ k) (7 * 2 ^ (l + t + 1)) (radius b) (gap b) +
      32 * radius b / D + 6) / 2⟩

theorem step_eq (i l t j : ℕ) (a b : Node) :
    state (step i l t j a b) = Short.step i l t j (state a) (state b) := by
  simp only [state, step, child_eq, phase_eq, radius_eq, gap_eq, Short.step, debt]

def zero : Node :=
  let z : Dot := ⟨⟨0, 0⟩,⟨0, 0⟩⟩
  ⟨z, z, 0⟩

def initial : Node :=
  let o : Dot := ⟨⟨D, 0⟩,⟨0, 0⟩⟩
  ⟨o, o, 0⟩

def advance (i l t : ℕ) (row : ℕ → Node) (j : ℕ) : Node :=
  step i l t j (if j ≤ t then Trace.indexed row j else zero)
    (if j = 0 then zero else Trace.indexed row (j - 1))

def walk (i l : ℕ) : ℕ → ℕ → Node
  | 0 => fun _ => initial
  | t + 1 => advance i l t (walk i l t)

theorem advance_eq (i l t : ℕ) (row : ℕ → Node) (j : ℕ) :
    state (advance i l t row j) =
      Short.advance i l t (fun k => state (row k)) j := by
  rw [advance, step_eq, Short.advance]
  simp only [Trace.indexed_eq, apply_ite state]
  have he : state zero = Short.zero := by
    simp [state, decode, zero, Diff.z, Short.zero]
  rw [he]

theorem walk_eq (i l t j : ℕ) :
    state (walk i l t j) = Short.prefix i l t j := by
  induction t generalizing j with
  | zero =>
    simp [state, walk, Short.prefix, decode, initial, Diff.z, Short.initial]
  | succ t ih =>
    rw [walk, advance_eq, Short.prefix]
    simp only [ih]

def reflect (a b : Node) : Node :=
  ⟨⟨a.lo.x.minus b.lo.x, a.lo.y.minus b.lo.y⟩,
   ⟨a.hi.x.minus b.hi.x, a.hi.y.minus b.hi.y⟩, b.err⟩

def mirror (i l u j : ℕ) : Node :=
  reflect (if j ≤ u then walk i l u j else zero) (walk i l (u + 1) j)

theorem mirror_eq (i l u j : ℕ) :
    state (mirror i l u j) = Short.mirror i l u j := by
  have he (a b : Node) : state (reflect a b) = Short.reflect (state a) (state b) := by
    simp only [state, reflect, Short.reflect, decode, Diff.minus_z]
  have hz : state zero = Short.zero := by simp [state, decode, zero, Diff.z, Short.zero]
  simp only [mirror, Short.mirror, he, apply_ite state, hz, walk_eq]

def signed (i l q u : ℕ) : Bool :=
  let r := mirror i l u
  decide (1000 * tally (fun j => (radius (r j) + (r j).err) * fare (depth u q) j)
    (u + 2) ≤ 999 * D * K)

theorem signed_eq (i l q u : ℕ) : signed i l q u = Short.signed i l q u := by
  have he (j : ℕ) : (mirror i l u j).err = (Short.mirror i l u j).err :=
    congrArg State.err (mirror_eq i l u j)
  simp only [signed, Short.signed, test, radius_eq, mirror_eq, he]

def signedTo (i l q n : ℕ) := Five.Baby.checkTo (fun k => signed i l q (k + 1)) n

theorem signedTo_eq (i l q n : ℕ) : signedTo i l q n = Short.signedTo i l q n := by
  simp only [signedTo, Short.signedTo, signed_eq]

def test (d n : ℕ) (r : ℕ → Node) : Bool :=
  decide (1000 * tally (fun j => (radius (r j) + (r j).err) * fare d j) (n + 1) ≤ 999 * D * K)

theorem test_eq (d n i l : ℕ) :
    test d n (walk i l n) = Short.test d n (Short.prefix i l n) := by
  have he (j : ℕ) : (walk i l n j).err = (Short.prefix i l n j).err :=
    congrArg State.err (walk_eq i l n j)
  simp only [test, Short.test, radius_eq, he, walk_eq]

end CollatzLocal.Narrow.Delayed.Short.Fast
end
