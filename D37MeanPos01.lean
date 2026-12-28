module
public import D37MeanLocations

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem ends73P0 : ∀ i < 82, Ticket anchor positions 73 (0+i) := by decide +kernel
theorem ends73 : ∀ i < 82, Ticket anchor positions 73 (0+i) :=
  ends73P0
#print axioms ends73

private theorem ends74P0 : ∀ i < 112, Ticket anchor positions 74 (0+i) := by decide +kernel
theorem ends74 : ∀ i < 112, Ticket anchor positions 74 (0+i) :=
  ends74P0
#print axioms ends74

private theorem ends75P0 : ∀ i < 128, Ticket anchor positions 75 (0+i) := by decide +kernel
private theorem ends75P1 : ∀ i < 44, Ticket anchor positions 75 (128+i) := by decide +kernel
theorem ends75 : ∀ i < 172, Ticket anchor positions 75 (0+i) :=
  (combine ends75P0 ends75P1)
#print axioms ends75

private theorem ends76P0 : ∀ i < 128, Ticket anchor positions 76 (0+i) := by decide +kernel
private theorem ends76P1 : ∀ i < 128, Ticket anchor positions 76 (128+i) := by decide +kernel
private theorem ends76P2 : ∀ i < 36, Ticket anchor positions 76 (256+i) := by decide +kernel
theorem ends76 : ∀ i < 292, Ticket anchor positions 76 (0+i) :=
  (combine ends76P0 (combine ends76P1 ends76P2))
#print axioms ends76

private theorem ends77P0 : ∀ i < 128, Ticket anchor positions 77 (0+i) := by decide +kernel
private theorem ends77P1 : ∀ i < 128, Ticket anchor positions 77 (128+i) := by decide +kernel
private theorem ends77P2 : ∀ i < 128, Ticket anchor positions 77 (256+i) := by decide +kernel
private theorem ends77P3 : ∀ i < 30, Ticket anchor positions 77 (384+i) := by decide +kernel
theorem ends77 : ∀ i < 414, Ticket anchor positions 77 (0+i) :=
  (combine (combine ends77P0 ends77P1) (combine ends77P2 ends77P3))
#print axioms ends77

private theorem ends78P0 : ∀ i < 128, Ticket anchor positions 78 (0+i) := by decide +kernel
private theorem ends78P1 : ∀ i < 128, Ticket anchor positions 78 (128+i) := by decide +kernel
private theorem ends78P2 : ∀ i < 128, Ticket anchor positions 78 (256+i) := by decide +kernel
private theorem ends78P3 : ∀ i < 125, Ticket anchor positions 78 (384+i) := by decide +kernel
theorem ends78 : ∀ i < 509, Ticket anchor positions 78 (0+i) :=
  (combine (combine ends78P0 ends78P1) (combine ends78P2 ends78P3))
#print axioms ends78

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
