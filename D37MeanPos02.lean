module
public import D37MeanLocations

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem ends79P0 : ∀ i < 128, Ticket anchor positions 79 (0+i) := by decide +kernel
private theorem ends79P1 : ∀ i < 128, Ticket anchor positions 79 (128+i) := by decide +kernel
private theorem ends79P2 : ∀ i < 128, Ticket anchor positions 79 (256+i) := by decide +kernel
private theorem ends79P3 : ∀ i < 128, Ticket anchor positions 79 (384+i) := by decide +kernel
private theorem ends79P4 : ∀ i < 36, Ticket anchor positions 79 (512+i) := by decide +kernel
theorem ends79 : ∀ i < 548, Ticket anchor positions 79 (0+i) :=
  (combine (combine ends79P0 ends79P1) (combine ends79P2 (combine ends79P3 ends79P4)))
#print axioms ends79

private theorem ends80P0 : ∀ i < 128, Ticket anchor positions 80 (0+i) := by decide +kernel
private theorem ends80P1 : ∀ i < 128, Ticket anchor positions 80 (128+i) := by decide +kernel
private theorem ends80P2 : ∀ i < 128, Ticket anchor positions 80 (256+i) := by decide +kernel
private theorem ends80P3 : ∀ i < 128, Ticket anchor positions 80 (384+i) := by decide +kernel
private theorem ends80P4 : ∀ i < 5, Ticket anchor positions 80 (512+i) := by decide +kernel
theorem ends80 : ∀ i < 517, Ticket anchor positions 80 (0+i) :=
  (combine (combine ends80P0 ends80P1) (combine ends80P2 (combine ends80P3 ends80P4)))
#print axioms ends80

private theorem ends81P0 : ∀ i < 128, Ticket anchor positions 81 (0+i) := by decide +kernel
private theorem ends81P1 : ∀ i < 128, Ticket anchor positions 81 (128+i) := by decide +kernel
private theorem ends81P2 : ∀ i < 128, Ticket anchor positions 81 (256+i) := by decide +kernel
private theorem ends81P3 : ∀ i < 78, Ticket anchor positions 81 (384+i) := by decide +kernel
theorem ends81 : ∀ i < 462, Ticket anchor positions 81 (0+i) :=
  (combine (combine ends81P0 ends81P1) (combine ends81P2 ends81P3))
#print axioms ends81

private theorem ends82P0 : ∀ i < 128, Ticket anchor positions 82 (0+i) := by decide +kernel
private theorem ends82P1 : ∀ i < 128, Ticket anchor positions 82 (128+i) := by decide +kernel
private theorem ends82P2 : ∀ i < 128, Ticket anchor positions 82 (256+i) := by decide +kernel
private theorem ends82P3 : ∀ i < 80, Ticket anchor positions 82 (384+i) := by decide +kernel
theorem ends82 : ∀ i < 464, Ticket anchor positions 82 (0+i) :=
  (combine (combine ends82P0 ends82P1) (combine ends82P2 ends82P3))
#print axioms ends82

private theorem ends83P0 : ∀ i < 128, Ticket anchor positions 83 (0+i) := by decide +kernel
private theorem ends83P1 : ∀ i < 128, Ticket anchor positions 83 (128+i) := by decide +kernel
private theorem ends83P2 : ∀ i < 128, Ticket anchor positions 83 (256+i) := by decide +kernel
private theorem ends83P3 : ∀ i < 128, Ticket anchor positions 83 (384+i) := by decide +kernel
private theorem ends83P4 : ∀ i < 59, Ticket anchor positions 83 (512+i) := by decide +kernel
theorem ends83 : ∀ i < 571, Ticket anchor positions 83 (0+i) :=
  (combine (combine ends83P0 ends83P1) (combine ends83P2 (combine ends83P3 ends83P4)))
#print axioms ends83

private theorem ends84P0 : ∀ i < 128, Ticket anchor positions 84 (0+i) := by decide +kernel
private theorem ends84P1 : ∀ i < 128, Ticket anchor positions 84 (128+i) := by decide +kernel
private theorem ends84P2 : ∀ i < 128, Ticket anchor positions 84 (256+i) := by decide +kernel
private theorem ends84P3 : ∀ i < 128, Ticket anchor positions 84 (384+i) := by decide +kernel
private theorem ends84P4 : ∀ i < 128, Ticket anchor positions 84 (512+i) := by decide +kernel
private theorem ends84P5 : ∀ i < 62, Ticket anchor positions 84 (640+i) := by decide +kernel
theorem ends84 : ∀ i < 702, Ticket anchor positions 84 (0+i) :=
  (combine (combine ends84P0 (combine ends84P1 ends84P2)) (combine ends84P3 (combine ends84P4 ends84P5)))
#print axioms ends84

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
