module

public import Level.Count.Power.PowerJets
public import Level.Count.Arc.ArcPacked

/-!
# Dyadic windows evaluated with a two-stage phase lookup

Force the residue indices before recursing. This gives the kernel a
common expression at sites shared by two consecutive updates.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit
open Five

def fastApprox : ℕ → ℕ → ℕ → Pair
  | 0 => fun i _ => if i = 0 then Pair.one else Pair.zero
  | r + 1 => fun i j =>
    let p := fun d t => atNat (fun h => atNat (fastApprox r h) (t % period r)) d
    let q := fun t => if i = 0 then Pair.zero else p (i - 1) t
    merge (p i (j + 1)) (q (j + 1)) (p i j) (q j) (packedPhase (address r j))

theorem fastApprox_eq (r i j : ℕ) : fastApprox r i j = approx r i j := by
  induction r generalizing i j with
  | zero => rfl
  | succ r ih =>
    rw [fastApprox,approx]
    simp only [atNat_eq,ih,packedPhase_eq (show address r j < 65536 from Nat.mod_lt _ (by decide))]

def fastMass (i b : ℕ) : ℕ :=
  acc (fun l => (atNat (fastApprox 15 i) ((32 * b + l) % period 15)).sq) 432

def validMass (i b : ℕ) : Bool :=
  decide (1001 * fastMass i b + 1001000 * 432 * (3 ^ 15 * 1000000) ^ 2 ≤ limit i * scale ^ 2)

theorem validMass_eq (i b : ℕ) : validMass i b = checkMass i b := by
  have h : fastMass i b = mass i b := by
    simp only [fastMass,mass,atNat_eq,fastApprox_eq]
  rw [validMass,checkMass,h]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem valid_start : validMass 0 0 = true := by decide +kernel

end CollatzLocal.Narrow.Orbit
end
