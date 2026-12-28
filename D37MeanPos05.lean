module
public import D37MeanLocations

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem ends97P0 : ∀ i < 128, Ticket anchor positions 97 (0+i) := by decide +kernel
private theorem ends97P1 : ∀ i < 128, Ticket anchor positions 97 (128+i) := by decide +kernel
private theorem ends97P2 : ∀ i < 128, Ticket anchor positions 97 (256+i) := by decide +kernel
private theorem ends97P3 : ∀ i < 65, Ticket anchor positions 97 (384+i) := by decide +kernel
theorem ends97 : ∀ i < 449, Ticket anchor positions 97 (0+i) :=
  (combine (combine ends97P0 ends97P1) (combine ends97P2 ends97P3))
#print axioms ends97

private theorem ends98P0 : ∀ i < 128, Ticket anchor positions 98 (0+i) := by decide +kernel
private theorem ends98P1 : ∀ i < 128, Ticket anchor positions 98 (128+i) := by decide +kernel
private theorem ends98P2 : ∀ i < 128, Ticket anchor positions 98 (256+i) := by decide +kernel
private theorem ends98P3 : ∀ i < 107, Ticket anchor positions 98 (384+i) := by decide +kernel
theorem ends98 : ∀ i < 491, Ticket anchor positions 98 (0+i) :=
  (combine (combine ends98P0 ends98P1) (combine ends98P2 ends98P3))
#print axioms ends98

private theorem ends99P0 : ∀ i < 128, Ticket anchor positions 99 (0+i) := by decide +kernel
private theorem ends99P1 : ∀ i < 128, Ticket anchor positions 99 (128+i) := by decide +kernel
private theorem ends99P2 : ∀ i < 128, Ticket anchor positions 99 (256+i) := by decide +kernel
private theorem ends99P3 : ∀ i < 27, Ticket anchor positions 99 (384+i) := by decide +kernel
theorem ends99 : ∀ i < 411, Ticket anchor positions 99 (0+i) :=
  (combine (combine ends99P0 ends99P1) (combine ends99P2 ends99P3))
#print axioms ends99

private theorem ends100P0 : ∀ i < 128, Ticket anchor positions 100 (0+i) := by decide +kernel
private theorem ends100P1 : ∀ i < 128, Ticket anchor positions 100 (128+i) := by decide +kernel
private theorem ends100P2 : ∀ i < 128, Ticket anchor positions 100 (256+i) := by decide +kernel
private theorem ends100P3 : ∀ i < 79, Ticket anchor positions 100 (384+i) := by decide +kernel
theorem ends100 : ∀ i < 463, Ticket anchor positions 100 (0+i) :=
  (combine (combine ends100P0 ends100P1) (combine ends100P2 ends100P3))
#print axioms ends100

private theorem ends101P0 : ∀ i < 128, Ticket anchor positions 101 (0+i) := by decide +kernel
private theorem ends101P1 : ∀ i < 128, Ticket anchor positions 101 (128+i) := by decide +kernel
private theorem ends101P2 : ∀ i < 128, Ticket anchor positions 101 (256+i) := by decide +kernel
private theorem ends101P3 : ∀ i < 91, Ticket anchor positions 101 (384+i) := by decide +kernel
theorem ends101 : ∀ i < 475, Ticket anchor positions 101 (0+i) :=
  (combine (combine ends101P0 ends101P1) (combine ends101P2 ends101P3))
#print axioms ends101

private theorem ends102P0 : ∀ i < 128, Ticket anchor positions 102 (0+i) := by decide +kernel
private theorem ends102P1 : ∀ i < 128, Ticket anchor positions 102 (128+i) := by decide +kernel
private theorem ends102P2 : ∀ i < 128, Ticket anchor positions 102 (256+i) := by decide +kernel
private theorem ends102P3 : ∀ i < 65, Ticket anchor positions 102 (384+i) := by decide +kernel
theorem ends102 : ∀ i < 449, Ticket anchor positions 102 (0+i) :=
  (combine (combine ends102P0 ends102P1) (combine ends102P2 ends102P3))
#print axioms ends102

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
