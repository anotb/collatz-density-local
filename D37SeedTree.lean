module
public import Init

/-! The complete low-rank search. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Tiny

def X : Nat := 426725071892609237027*2^62
def R : Nat := 2^64
def T : Nat := 231286882018804460*2^131
def first : Nat := 1967922047759567949977649438015759843328
def last : Nat := 1967922047759567949995640479659699732480

def viable (n j a : Nat) : Bool :=
  decide (a ≤ X+R ∧ a%3^j = T%3^j ∧
    X*2^(29-j) + 3^j*2^n*2^(29-j) < (a+R)*2^(29-j) + 3^j*2^n*3^(29-j))

def finish (j a : Nat) := decide (j = 29 ∧ (a = first ∨ a = last))

def scan : Nat → Nat → Nat → Bool
  | 0,j,a => if viable 0 j a then finish j a else true
  | n+1,j,a => if viable (n+1) j a then
        if j = 29 then finish j a else scan n j a && scan n (j+1) (a+3^j*2^n)
      else true

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem tree : scan 131 0 0 = true := by decide +kernel


#print axioms tree
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Tiny
end
