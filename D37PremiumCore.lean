module
public import D37LiteReplay

/-! Full-resolution opening schedules with 15-bit references. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Premium
open Lite (K B D pid mesh rank old shift terms mult lag mass price reflected allowed profile
  Witness Valid Advance Law book bridgeEdge)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

def idx (z i : Nat) := (z >>> (61+15*i)) % 32768
def mirror (z : Nat) := (z >>> 76) % 8192
def refl (z : Nat) := (z >>> 89) % 8192

def edges (f : Nat → Nat) (p z j : Nat) : Nat → Bool
  | 0 => true
  | i+1 => decide (idx z i < j) && allowed p z (f (idx z i)) i && edges f p z j i

def check (prof f : Nat → Nat) (q j : Nat) : Bool :=
  let z := f j
  let p := prof (pid z)
  let v := fun i => D (f (idx z i))
  decide (old p = q+50+13*(K z-rank p)) &&
    edges f p z j (terms p) &&
    if terms p = 1 then reflected p (mesh z) (mirror z) (refl z) (v 0) (D z)
    else price p (mesh z) v (D z)

def ref (z j : Nat) := (z >>> (48 + 27*j)) % 32768
def exp (z j : Nat) := (z >>> (63 + 27*j)) % 4096
def need (s : Witness) (z j : Nat) : Bool :=
  let y := s.coarse j (ref z j)
  decide (ref z j ≤ s.top j) && decide (K y ≤ K z) &&
  decide (B y ≤ B z + 3 * (K z-K y)) && decide (256*exp z j ≤ D y)

def coarseCheck (s : Witness) (t j : Nat) := check s.profile (s.coarse t) 340 j

variable {P : Nat → Nat → Nat → Prop} {f : Nat → Nat} {p q i j n : Nat}

theorem edge_at {z : Nat} (e : edges f p z j n = true) (hi : i < n) :
    idx z i < j ∧ allowed p z (f (idx z i)) i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [edges,Bool.and_eq_true,decide_eq_true_eq] at e
    by_cases a : i = n
    · rw [a]; exact e.1
    exact ih e.2 (by omega)

theorem local_step (advance : Advance P)
    (laws : ∀ t : Nat, t < 512 → Law P q (profile t))
    (pass : check profile f q j = true) (prev : ∀ i < j, Valid P (f i)) :
    Valid P (f j) := by
  let z := f j
  let p := profile (pid z)
  let v := fun i => D (f (idx z i))
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
  have he : edges f p z j (terms p) = true := pass.1.2
  have hlen : 0 < terms p := book z
  have ok0 := (edge_at he hlen).2
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok0
  refine laws (pid z) (Nat.mod_lt _ (by decide)) (K z) (B z) (D z)
    (mesh z) (mirror z) (refl z) v pass.1.1 ?_ ?_ ?_ ?_ ?_ pass.2
  · change rank p ≤ K z
    omega
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · intro i hi
    obtain ⟨hi',ha⟩ := edge_at he hi
    exact bridgeEdge advance ha (prev _ hi')



#print axioms edge_at
#print axioms local_step
end CollatzLocal.Narrow.DensityRoute.Port.Premium
end
