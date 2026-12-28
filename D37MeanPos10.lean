module
public import D37MeanLocations

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem ends127P0 : ∀ i < 128, Ticket anchor positions 127 (0+i) := by decide +kernel
private theorem ends127P1 : ∀ i < 14, Ticket anchor positions 127 (128+i) := by decide +kernel
theorem ends127 : ∀ i < 142, Ticket anchor positions 127 (0+i) :=
  (combine ends127P0 ends127P1)
#print axioms ends127

private theorem ends128P0 : ∀ i < 128, Ticket anchor positions 128 (0+i) := by decide +kernel
private theorem ends128P1 : ∀ i < 59, Ticket anchor positions 128 (128+i) := by decide +kernel
theorem ends128 : ∀ i < 187, Ticket anchor positions 128 (0+i) :=
  (combine ends128P0 ends128P1)
#print axioms ends128

private theorem ends129P0 : ∀ i < 128, Ticket anchor positions 129 (0+i) := by decide +kernel
private theorem ends129P1 : ∀ i < 50, Ticket anchor positions 129 (128+i) := by decide +kernel
theorem ends129 : ∀ i < 178, Ticket anchor positions 129 (0+i) :=
  (combine ends129P0 ends129P1)
#print axioms ends129

private theorem ends130P0 : ∀ i < 128, Ticket anchor positions 130 (0+i) := by decide +kernel
private theorem ends130P1 : ∀ i < 87, Ticket anchor positions 130 (128+i) := by decide +kernel
theorem ends130 : ∀ i < 215, Ticket anchor positions 130 (0+i) :=
  (combine ends130P0 ends130P1)
#print axioms ends130

private theorem ends131P0 : ∀ i < 128, Ticket anchor positions 131 (0+i) := by decide +kernel
private theorem ends131P1 : ∀ i < 61, Ticket anchor positions 131 (128+i) := by decide +kernel
theorem ends131 : ∀ i < 189, Ticket anchor positions 131 (0+i) :=
  (combine ends131P0 ends131P1)
#print axioms ends131

private theorem ends132P0 : ∀ i < 128, Ticket anchor positions 132 (0+i) := by decide +kernel
private theorem ends132P1 : ∀ i < 95, Ticket anchor positions 132 (128+i) := by decide +kernel
theorem ends132 : ∀ i < 223, Ticket anchor positions 132 (0+i) :=
  (combine ends132P0 ends132P1)
#print axioms ends132

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
