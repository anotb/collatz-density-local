module
public import D37MeanLocations

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem ends91P0 : ∀ i < 128, Ticket anchor positions 91 (0+i) := by decide +kernel
private theorem ends91P1 : ∀ i < 128, Ticket anchor positions 91 (128+i) := by decide +kernel
private theorem ends91P2 : ∀ i < 128, Ticket anchor positions 91 (256+i) := by decide +kernel
private theorem ends91P3 : ∀ i < 128, Ticket anchor positions 91 (384+i) := by decide +kernel
private theorem ends91P4 : ∀ i < 62, Ticket anchor positions 91 (512+i) := by decide +kernel
theorem ends91 : ∀ i < 574, Ticket anchor positions 91 (0+i) :=
  (combine (combine ends91P0 ends91P1) (combine ends91P2 (combine ends91P3 ends91P4)))
#print axioms ends91

private theorem ends92P0 : ∀ i < 128, Ticket anchor positions 92 (0+i) := by decide +kernel
private theorem ends92P1 : ∀ i < 128, Ticket anchor positions 92 (128+i) := by decide +kernel
private theorem ends92P2 : ∀ i < 128, Ticket anchor positions 92 (256+i) := by decide +kernel
private theorem ends92P3 : ∀ i < 128, Ticket anchor positions 92 (384+i) := by decide +kernel
private theorem ends92P4 : ∀ i < 45, Ticket anchor positions 92 (512+i) := by decide +kernel
theorem ends92 : ∀ i < 557, Ticket anchor positions 92 (0+i) :=
  (combine (combine ends92P0 ends92P1) (combine ends92P2 (combine ends92P3 ends92P4)))
#print axioms ends92

private theorem ends93P0 : ∀ i < 128, Ticket anchor positions 93 (0+i) := by decide +kernel
private theorem ends93P1 : ∀ i < 128, Ticket anchor positions 93 (128+i) := by decide +kernel
private theorem ends93P2 : ∀ i < 128, Ticket anchor positions 93 (256+i) := by decide +kernel
private theorem ends93P3 : ∀ i < 119, Ticket anchor positions 93 (384+i) := by decide +kernel
theorem ends93 : ∀ i < 503, Ticket anchor positions 93 (0+i) :=
  (combine (combine ends93P0 ends93P1) (combine ends93P2 ends93P3))
#print axioms ends93

private theorem ends94P0 : ∀ i < 128, Ticket anchor positions 94 (0+i) := by decide +kernel
private theorem ends94P1 : ∀ i < 128, Ticket anchor positions 94 (128+i) := by decide +kernel
private theorem ends94P2 : ∀ i < 128, Ticket anchor positions 94 (256+i) := by decide +kernel
private theorem ends94P3 : ∀ i < 121, Ticket anchor positions 94 (384+i) := by decide +kernel
theorem ends94 : ∀ i < 505, Ticket anchor positions 94 (0+i) :=
  (combine (combine ends94P0 ends94P1) (combine ends94P2 ends94P3))
#print axioms ends94

private theorem ends95P0 : ∀ i < 128, Ticket anchor positions 95 (0+i) := by decide +kernel
private theorem ends95P1 : ∀ i < 128, Ticket anchor positions 95 (128+i) := by decide +kernel
private theorem ends95P2 : ∀ i < 128, Ticket anchor positions 95 (256+i) := by decide +kernel
private theorem ends95P3 : ∀ i < 85, Ticket anchor positions 95 (384+i) := by decide +kernel
theorem ends95 : ∀ i < 469, Ticket anchor positions 95 (0+i) :=
  (combine (combine ends95P0 ends95P1) (combine ends95P2 ends95P3))
#print axioms ends95

private theorem ends96P0 : ∀ i < 128, Ticket anchor positions 96 (0+i) := by decide +kernel
private theorem ends96P1 : ∀ i < 128, Ticket anchor positions 96 (128+i) := by decide +kernel
private theorem ends96P2 : ∀ i < 117, Ticket anchor positions 96 (256+i) := by decide +kernel
theorem ends96 : ∀ i < 373, Ticket anchor positions 96 (0+i) :=
  (combine ends96P0 (combine ends96P1 ends96P2))
#print axioms ends96

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
