module
public import D37MeanLocations

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem ends121P0 : ∀ i < 128, Ticket anchor positions 121 (0+i) := by decide +kernel
private theorem ends121P1 : ∀ i < 96, Ticket anchor positions 121 (128+i) := by decide +kernel
theorem ends121 : ∀ i < 224, Ticket anchor positions 121 (0+i) :=
  (combine ends121P0 ends121P1)
#print axioms ends121

private theorem ends122P0 : ∀ i < 128, Ticket anchor positions 122 (0+i) := by decide +kernel
private theorem ends122P1 : ∀ i < 54, Ticket anchor positions 122 (128+i) := by decide +kernel
theorem ends122 : ∀ i < 182, Ticket anchor positions 122 (0+i) :=
  (combine ends122P0 ends122P1)
#print axioms ends122

private theorem ends123P0 : ∀ i < 128, Ticket anchor positions 123 (0+i) := by decide +kernel
private theorem ends123P1 : ∀ i < 29, Ticket anchor positions 123 (128+i) := by decide +kernel
theorem ends123 : ∀ i < 157, Ticket anchor positions 123 (0+i) :=
  (combine ends123P0 ends123P1)
#print axioms ends123

private theorem ends124P0 : ∀ i < 128, Ticket anchor positions 124 (0+i) := by decide +kernel
private theorem ends124P1 : ∀ i < 64, Ticket anchor positions 124 (128+i) := by decide +kernel
theorem ends124 : ∀ i < 192, Ticket anchor positions 124 (0+i) :=
  (combine ends124P0 ends124P1)
#print axioms ends124

private theorem ends125P0 : ∀ i < 128, Ticket anchor positions 125 (0+i) := by decide +kernel
private theorem ends125P1 : ∀ i < 52, Ticket anchor positions 125 (128+i) := by decide +kernel
theorem ends125 : ∀ i < 180, Ticket anchor positions 125 (0+i) :=
  (combine ends125P0 ends125P1)
#print axioms ends125

private theorem ends126P0 : ∀ i < 128, Ticket anchor positions 126 (0+i) := by decide +kernel
private theorem ends126P1 : ∀ i < 24, Ticket anchor positions 126 (128+i) := by decide +kernel
theorem ends126 : ∀ i < 152, Ticket anchor positions 126 (0+i) :=
  (combine ends126P0 ends126P1)
#print axioms ends126

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
