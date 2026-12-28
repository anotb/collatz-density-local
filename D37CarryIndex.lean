module
public import D37CarrySquare

/-! A packed key and a consecutively checked segment of the key table. -/
@[expose] public section
namespace CollatzLocal.CarryCheck

def width (v : Nat) := 38+v%2
def code (v : Nat) := (v >>> 1)%1048576
def offset (v : Nat) := (v >>> 21)%524288
def length (v : Nat) := (v >>> 40)%262144
def shift (v : Nat) := (v >>> 58)%4
def Entry (v : Nat) := Row (width v) (code v) (offset v) (length v) (shift v)

inductive Catalog (F : Nat → Nat) : Nat → Nat → Prop
  | one {i v} (eqn : F i = v) (checked : Entry v) : Catalog F i (i+1)
  | add {a b c} (l : Catalog F a b) (r : Catalog F b c) : Catalog F a c

#print axioms Catalog.one
end CollatzLocal.CarryCheck
end
