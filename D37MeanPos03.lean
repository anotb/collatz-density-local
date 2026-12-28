module
public import D37MeanLocations

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem ends85P0 : ∀ i < 128, Ticket anchor positions 85 (0+i) := by decide +kernel
private theorem ends85P1 : ∀ i < 128, Ticket anchor positions 85 (128+i) := by decide +kernel
private theorem ends85P2 : ∀ i < 128, Ticket anchor positions 85 (256+i) := by decide +kernel
private theorem ends85P3 : ∀ i < 128, Ticket anchor positions 85 (384+i) := by decide +kernel
private theorem ends85P4 : ∀ i < 73, Ticket anchor positions 85 (512+i) := by decide +kernel
theorem ends85 : ∀ i < 585, Ticket anchor positions 85 (0+i) :=
  (combine (combine ends85P0 ends85P1) (combine ends85P2 (combine ends85P3 ends85P4)))
#print axioms ends85

private theorem ends86P0 : ∀ i < 128, Ticket anchor positions 86 (0+i) := by decide +kernel
private theorem ends86P1 : ∀ i < 128, Ticket anchor positions 86 (128+i) := by decide +kernel
private theorem ends86P2 : ∀ i < 128, Ticket anchor positions 86 (256+i) := by decide +kernel
private theorem ends86P3 : ∀ i < 128, Ticket anchor positions 86 (384+i) := by decide +kernel
private theorem ends86P4 : ∀ i < 7, Ticket anchor positions 86 (512+i) := by decide +kernel
theorem ends86 : ∀ i < 519, Ticket anchor positions 86 (0+i) :=
  (combine (combine ends86P0 ends86P1) (combine ends86P2 (combine ends86P3 ends86P4)))
#print axioms ends86

private theorem ends87P0 : ∀ i < 128, Ticket anchor positions 87 (0+i) := by decide +kernel
private theorem ends87P1 : ∀ i < 128, Ticket anchor positions 87 (128+i) := by decide +kernel
private theorem ends87P2 : ∀ i < 128, Ticket anchor positions 87 (256+i) := by decide +kernel
private theorem ends87P3 : ∀ i < 6, Ticket anchor positions 87 (384+i) := by decide +kernel
theorem ends87 : ∀ i < 390, Ticket anchor positions 87 (0+i) :=
  (combine (combine ends87P0 ends87P1) (combine ends87P2 ends87P3))
#print axioms ends87

private theorem ends88P0 : ∀ i < 128, Ticket anchor positions 88 (0+i) := by decide +kernel
private theorem ends88P1 : ∀ i < 128, Ticket anchor positions 88 (128+i) := by decide +kernel
private theorem ends88P2 : ∀ i < 94, Ticket anchor positions 88 (256+i) := by decide +kernel
theorem ends88 : ∀ i < 350, Ticket anchor positions 88 (0+i) :=
  (combine ends88P0 (combine ends88P1 ends88P2))
#print axioms ends88

private theorem ends89P0 : ∀ i < 128, Ticket anchor positions 89 (0+i) := by decide +kernel
private theorem ends89P1 : ∀ i < 128, Ticket anchor positions 89 (128+i) := by decide +kernel
private theorem ends89P2 : ∀ i < 128, Ticket anchor positions 89 (256+i) := by decide +kernel
private theorem ends89P3 : ∀ i < 6, Ticket anchor positions 89 (384+i) := by decide +kernel
theorem ends89 : ∀ i < 390, Ticket anchor positions 89 (0+i) :=
  (combine (combine ends89P0 ends89P1) (combine ends89P2 ends89P3))
#print axioms ends89

private theorem ends90P0 : ∀ i < 128, Ticket anchor positions 90 (0+i) := by decide +kernel
private theorem ends90P1 : ∀ i < 128, Ticket anchor positions 90 (128+i) := by decide +kernel
private theorem ends90P2 : ∀ i < 128, Ticket anchor positions 90 (256+i) := by decide +kernel
private theorem ends90P3 : ∀ i < 103, Ticket anchor positions 90 (384+i) := by decide +kernel
theorem ends90 : ∀ i < 487, Ticket anchor positions 90 (0+i) :=
  (combine (combine ends90P0 ends90P1) (combine ends90P2 ends90P3))
#print axioms ends90

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
