module
public import D37MeanFine
public import Mathlib.Tactic.Eval

/-! The evaluator proposes the next packed table. Its entire content is
checked against the recurrence by the independent equality proof. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 6000

inductive Bundle where
  | single (n : Nat)
  | pair (l r : Bundle)
deriving Lean.ToExpr

def Bundle.page : Bundle → Nat → Nat
  | .single n, _ => n
  | .pair l r, i => if i%2 = 0 then l.page (i/2) else r.page (i/2)

def Bundle.val (P : Bundle) (t i : Nat) : Nat :=
  if i ≥ M then 0 else
  let size := width t * 64
  (P.page (i/16) >>> (size*(i%16))) % (1 <<< size)

def pack16 (size : Nat) (a : Array Nat) (o : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (pack16 size a o n <<< size) + a[o+15-n]?.getD 0

def bundle (size : Nat) (a : Array Nat) : Nat → Nat → Nat → Bundle
  | 0, i, _ => .single (pack16 size a (16*i) 16)
  | n+1, i, step => .pair (bundle size a n i (2*step)) (bundle size a n (i+step) (2*step))

def make (f : Nat → Nat) (t d : Nat) : Bundle := Id.run do
  let mut a := (Array.range M).map f
  for i in [0:d] do
    let u := t-(i+1)
    let rows := a
    a := (Array.range M).map fun c => update (fun k => rows[k]?.getD 0) u (grid c)
  return bundle (width (t-d)*64) a 10 0 1

def source0 (_ : Nat) := 0

def Connect (src dst : Nat → Nat) (t d : Nat) (c : Nat) : Prop :=
  node grid src t d c = dst c

instance (src dst : Nat → Nat) (t d c : Nat) : Decidable (Connect src dst t d c) := by
  unfold Connect; infer_instance

def actual (t : Nat) := node grid source0 588 (588-t)

theorem origin : actual 588 = source0 := rfl

#print axioms origin
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
