module
public import D37MeanLocations

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem ends115P0 : ∀ i < 128, Ticket anchor positions 115 (0+i) := by decide +kernel
private theorem ends115P1 : ∀ i < 128, Ticket anchor positions 115 (128+i) := by decide +kernel
private theorem ends115P2 : ∀ i < 61, Ticket anchor positions 115 (256+i) := by decide +kernel
theorem ends115 : ∀ i < 317, Ticket anchor positions 115 (0+i) :=
  (combine ends115P0 (combine ends115P1 ends115P2))
#print axioms ends115

private theorem ends116P0 : ∀ i < 128, Ticket anchor positions 116 (0+i) := by decide +kernel
private theorem ends116P1 : ∀ i < 128, Ticket anchor positions 116 (128+i) := by decide +kernel
private theorem ends116P2 : ∀ i < 61, Ticket anchor positions 116 (256+i) := by decide +kernel
theorem ends116 : ∀ i < 317, Ticket anchor positions 116 (0+i) :=
  (combine ends116P0 (combine ends116P1 ends116P2))
#print axioms ends116

private theorem ends117P0 : ∀ i < 128, Ticket anchor positions 117 (0+i) := by decide +kernel
private theorem ends117P1 : ∀ i < 128, Ticket anchor positions 117 (128+i) := by decide +kernel
private theorem ends117P2 : ∀ i < 66, Ticket anchor positions 117 (256+i) := by decide +kernel
theorem ends117 : ∀ i < 322, Ticket anchor positions 117 (0+i) :=
  (combine ends117P0 (combine ends117P1 ends117P2))
#print axioms ends117

private theorem ends118P0 : ∀ i < 128, Ticket anchor positions 118 (0+i) := by decide +kernel
private theorem ends118P1 : ∀ i < 128, Ticket anchor positions 118 (128+i) := by decide +kernel
private theorem ends118P2 : ∀ i < 56, Ticket anchor positions 118 (256+i) := by decide +kernel
theorem ends118 : ∀ i < 312, Ticket anchor positions 118 (0+i) :=
  (combine ends118P0 (combine ends118P1 ends118P2))
#print axioms ends118

private theorem ends119P0 : ∀ i < 128, Ticket anchor positions 119 (0+i) := by decide +kernel
private theorem ends119P1 : ∀ i < 128, Ticket anchor positions 119 (128+i) := by decide +kernel
private theorem ends119P2 : ∀ i < 32, Ticket anchor positions 119 (256+i) := by decide +kernel
theorem ends119 : ∀ i < 288, Ticket anchor positions 119 (0+i) :=
  (combine ends119P0 (combine ends119P1 ends119P2))
#print axioms ends119

private theorem ends120P0 : ∀ i < 128, Ticket anchor positions 120 (0+i) := by decide +kernel
private theorem ends120P1 : ∀ i < 128, Ticket anchor positions 120 (128+i) := by decide +kernel
private theorem ends120P2 : ∀ i < 75, Ticket anchor positions 120 (256+i) := by decide +kernel
theorem ends120 : ∀ i < 331, Ticket anchor positions 120 (0+i) :=
  (combine ends120P0 (combine ends120P1 ends120P2))
#print axioms ends120

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
