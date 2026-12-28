module
public import D37MeanLocations

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem ends133P0 : ∀ i < 128, Ticket anchor positions 133 (0+i) := by decide +kernel
private theorem ends133P1 : ∀ i < 94, Ticket anchor positions 133 (128+i) := by decide +kernel
theorem ends133 : ∀ i < 222, Ticket anchor positions 133 (0+i) :=
  (combine ends133P0 ends133P1)
#print axioms ends133

private theorem ends134P0 : ∀ i < 128, Ticket anchor positions 134 (0+i) := by decide +kernel
private theorem ends134P1 : ∀ i < 35, Ticket anchor positions 134 (128+i) := by decide +kernel
theorem ends134 : ∀ i < 163, Ticket anchor positions 134 (0+i) :=
  (combine ends134P0 ends134P1)
#print axioms ends134

private theorem ends135P0 : ∀ i < 128, Ticket anchor positions 135 (0+i) := by decide +kernel
private theorem ends135P1 : ∀ i < 16, Ticket anchor positions 135 (128+i) := by decide +kernel
theorem ends135 : ∀ i < 144, Ticket anchor positions 135 (0+i) :=
  (combine ends135P0 ends135P1)
#print axioms ends135

private theorem ends136P0 : ∀ i < 128, Ticket anchor positions 136 (0+i) := by decide +kernel
private theorem ends136P1 : ∀ i < 31, Ticket anchor positions 136 (128+i) := by decide +kernel
theorem ends136 : ∀ i < 159, Ticket anchor positions 136 (0+i) :=
  (combine ends136P0 ends136P1)
#print axioms ends136

private theorem ends137P0 : ∀ i < 128, Ticket anchor positions 137 (0+i) := by decide +kernel
private theorem ends137P1 : ∀ i < 40, Ticket anchor positions 137 (128+i) := by decide +kernel
theorem ends137 : ∀ i < 168, Ticket anchor positions 137 (0+i) :=
  (combine ends137P0 ends137P1)
#print axioms ends137

private theorem ends138P0 : ∀ i < 128, Ticket anchor positions 138 (0+i) := by decide +kernel
private theorem ends138P1 : ∀ i < 43, Ticket anchor positions 138 (128+i) := by decide +kernel
theorem ends138 : ∀ i < 171, Ticket anchor positions 138 (0+i) :=
  (combine ends138P0 ends138P1)
#print axioms ends138

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
