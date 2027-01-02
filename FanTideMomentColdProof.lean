module
public import FanTideMomentCut
public meta import FanVectorRead

/-! The twenty-five dates at the entrance row 146 modulo 243. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 650000000
set_option maxRecDepth 22000
set_option exponentiation.threshold 150000

private noncomputable def posOneV : ℕ → ℕ := vectorFan% "Tide10k1s1.bin"
private theorem posOneF : Cold.front 1 true posOneV = true := by decide +kernel
private theorem posOneT : Cold.tail 1 true posOneV 15 = true := by decide +kernel
private theorem posOne : Cold.checks 1 true (10+15) = true :=
  @Cold.combine 1 true posOneV posOneF 15 posOneT

private noncomputable def negOneV : ℕ → ℕ := vectorFan% "Tide10k1s0.bin"
private theorem negOneF : Cold.front 1 false negOneV = true := by decide +kernel
private theorem negOneT : Cold.tail 1 false negOneV 15 = true := by decide +kernel
private theorem negOne : Cold.checks 1 false (10+15) = true :=
  @Cold.combine 1 false negOneV negOneF 15 negOneT

private noncomputable def negTwoV : ℕ → ℕ := vectorFan% "Tide10k2s0.bin"
private theorem negTwoF : Cold.front 2 false negTwoV = true := by decide +kernel
private theorem negTwoT : Cold.tail 2 false negTwoV 15 = true := by decide +kernel
private theorem negTwo : Cold.checks 2 false (10+15) = true :=
  @Cold.combine 2 false negTwoV negTwoF 15 negTwoT

private noncomputable def posThreeV : ℕ → ℕ := vectorFan% "Tide10k3s1.bin"
private theorem posThreeF : Cold.front 3 true posThreeV = true := by decide +kernel
private theorem posThreeT : Cold.tail 3 true posThreeV 15 = true := by decide +kernel
private theorem posThree : Cold.checks 3 true (10+15) = true :=
  @Cold.combine 3 true posThreeV posThreeF 15 posThreeT

private noncomputable def negThreeV : ℕ → ℕ := vectorFan% "Tide10k3s0.bin"
private theorem negThreeF : Cold.front 3 false negThreeV = true := by decide +kernel
private theorem negThreeT : Cold.tail 3 false negThreeV 15 = true := by decide +kernel
private theorem negThree : Cold.checks 3 false (10+15) = true :=
  @Cold.combine 3 false negThreeV negThreeF 15 negThreeT

def wanted (k : ℕ) (up : Bool) := k=1 ∨ (k=2 ∧ up=false) ∨ k=3

theorem cold_check {k : ℕ} {up : Bool} (h : wanted k up) : Cold.checks k up 25 = true := by
  rcases h with rfl|⟨rfl,rfl⟩|rfl
  · cases up
    · exact negOne
    · exact posOne
  · exact negTwo
  · cases up
    · exact negThree
    · exact posThree

theorem cold_bound {k : ℕ} {up : Bool} (h : wanted k up) {t x : ℕ} (ht : t<25) (hr : x%243=146) :
    orient up (moment k t x) ≤ 2*(coldCap k up t:ℝ)/1073741824-1 :=
  moment_bound (by decide : 6≤10) (by omega) (by omega) (Cold.candidate (cold_check h) ht hr)

#print axioms cold_bound
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
end
