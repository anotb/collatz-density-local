module
public import D37CarryIndex

/-! A routing word picks a row, its two high positions, a duration and a digit. -/
@[expose] public section
namespace CollatzLocal.CarryCheck

def unitAt (i : Nat) := i+i/2+1
def idAt (v : Nat) := v%16384
def durAt (v : Nat) := (v >>> 14)%32+38
def hiAt (v : Nat) := (v >>> 19)%32+38
def loAt (v : Nat) := (v >>> 24)%32+38
def tagAt (v : Nat) := (v >>> 29)%2+1

def probe (K F : Nat → Nat) (i v : Nat) : Bool :=
  let z := unitAt i
  let r := K (idAt v)
  let a := durAt v
  let e := a-shift r
  let u := F ((2^e*z)%6561)
  Nat.blt (idAt v) 10852 && Nat.ble (width r) (loAt v) &&
    Nat.blt (loAt v) (hiAt v) && Nat.blt (hiAt v) a &&
    Nat.ble (shift r) a && Nat.ble 38 e && Nat.ble e 57 && Nat.ble a 78 &&
    Nat.ble 4601 u && Nat.ble u 57000 && Nat.blt (6*u+26) (length r) &&
    Nat.beq ((2^(hiAt v)+3*2^(loAt v)+9*code r+1594323*tagAt v)%4782969)
      ((2^a*z)%4782969)

def sectionTest (K F : Nat → Nat) (a X : Nat) : Nat → Bool
  | 0 => true
  | n+1 => probe K F (a+n) ((X >>> (32*n))%4294967296) && sectionTest K F a X n

inductive Routed (K F : Nat → Nat) : Nat → Nat → Prop
  | piece {a n X} (h : sectionTest K F a X n = true) : Routed K F a (a+n)
  | add {a b c} (l : Routed K F a b) (r : Routed K F b c) : Routed K F a c

#print axioms Routed.add
end CollatzLocal.CarryCheck
end
