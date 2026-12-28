module
public import D37MeanLocations

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem ends103P0 : ∀ i < 128, Ticket anchor positions 103 (0+i) := by decide +kernel
private theorem ends103P1 : ∀ i < 128, Ticket anchor positions 103 (128+i) := by decide +kernel
private theorem ends103P2 : ∀ i < 128, Ticket anchor positions 103 (256+i) := by decide +kernel
private theorem ends103P3 : ∀ i < 87, Ticket anchor positions 103 (384+i) := by decide +kernel
theorem ends103 : ∀ i < 471, Ticket anchor positions 103 (0+i) :=
  (combine (combine ends103P0 ends103P1) (combine ends103P2 ends103P3))
#print axioms ends103

private theorem ends104P0 : ∀ i < 128, Ticket anchor positions 104 (0+i) := by decide +kernel
private theorem ends104P1 : ∀ i < 128, Ticket anchor positions 104 (128+i) := by decide +kernel
private theorem ends104P2 : ∀ i < 128, Ticket anchor positions 104 (256+i) := by decide +kernel
private theorem ends104P3 : ∀ i < 50, Ticket anchor positions 104 (384+i) := by decide +kernel
theorem ends104 : ∀ i < 434, Ticket anchor positions 104 (0+i) :=
  (combine (combine ends104P0 ends104P1) (combine ends104P2 ends104P3))
#print axioms ends104

private theorem ends105P0 : ∀ i < 128, Ticket anchor positions 105 (0+i) := by decide +kernel
private theorem ends105P1 : ∀ i < 128, Ticket anchor positions 105 (128+i) := by decide +kernel
private theorem ends105P2 : ∀ i < 128, Ticket anchor positions 105 (256+i) := by decide +kernel
private theorem ends105P3 : ∀ i < 55, Ticket anchor positions 105 (384+i) := by decide +kernel
theorem ends105 : ∀ i < 439, Ticket anchor positions 105 (0+i) :=
  (combine (combine ends105P0 ends105P1) (combine ends105P2 ends105P3))
#print axioms ends105

private theorem ends106P0 : ∀ i < 128, Ticket anchor positions 106 (0+i) := by decide +kernel
private theorem ends106P1 : ∀ i < 128, Ticket anchor positions 106 (128+i) := by decide +kernel
private theorem ends106P2 : ∀ i < 128, Ticket anchor positions 106 (256+i) := by decide +kernel
private theorem ends106P3 : ∀ i < 61, Ticket anchor positions 106 (384+i) := by decide +kernel
theorem ends106 : ∀ i < 445, Ticket anchor positions 106 (0+i) :=
  (combine (combine ends106P0 ends106P1) (combine ends106P2 ends106P3))
#print axioms ends106

private theorem ends107P0 : ∀ i < 128, Ticket anchor positions 107 (0+i) := by decide +kernel
private theorem ends107P1 : ∀ i < 128, Ticket anchor positions 107 (128+i) := by decide +kernel
private theorem ends107P2 : ∀ i < 68, Ticket anchor positions 107 (256+i) := by decide +kernel
theorem ends107 : ∀ i < 324, Ticket anchor positions 107 (0+i) :=
  (combine ends107P0 (combine ends107P1 ends107P2))
#print axioms ends107

private theorem ends108P0 : ∀ i < 128, Ticket anchor positions 108 (0+i) := by decide +kernel
private theorem ends108P1 : ∀ i < 128, Ticket anchor positions 108 (128+i) := by decide +kernel
private theorem ends108P2 : ∀ i < 49, Ticket anchor positions 108 (256+i) := by decide +kernel
theorem ends108 : ∀ i < 305, Ticket anchor positions 108 (0+i) :=
  (combine ends108P0 (combine ends108P1 ends108P2))
#print axioms ends108

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
