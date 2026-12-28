module
public import D37MeanLocations

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem ends109P0 : ∀ i < 128, Ticket anchor positions 109 (0+i) := by decide +kernel
private theorem ends109P1 : ∀ i < 128, Ticket anchor positions 109 (128+i) := by decide +kernel
private theorem ends109P2 : ∀ i < 117, Ticket anchor positions 109 (256+i) := by decide +kernel
theorem ends109 : ∀ i < 373, Ticket anchor positions 109 (0+i) :=
  (combine ends109P0 (combine ends109P1 ends109P2))
#print axioms ends109

private theorem ends110P0 : ∀ i < 128, Ticket anchor positions 110 (0+i) := by decide +kernel
private theorem ends110P1 : ∀ i < 128, Ticket anchor positions 110 (128+i) := by decide +kernel
private theorem ends110P2 : ∀ i < 113, Ticket anchor positions 110 (256+i) := by decide +kernel
theorem ends110 : ∀ i < 369, Ticket anchor positions 110 (0+i) :=
  (combine ends110P0 (combine ends110P1 ends110P2))
#print axioms ends110

private theorem ends111P0 : ∀ i < 128, Ticket anchor positions 111 (0+i) := by decide +kernel
private theorem ends111P1 : ∀ i < 128, Ticket anchor positions 111 (128+i) := by decide +kernel
private theorem ends111P2 : ∀ i < 128, Ticket anchor positions 111 (256+i) := by decide +kernel
private theorem ends111P3 : ∀ i < 67, Ticket anchor positions 111 (384+i) := by decide +kernel
theorem ends111 : ∀ i < 451, Ticket anchor positions 111 (0+i) :=
  (combine (combine ends111P0 ends111P1) (combine ends111P2 ends111P3))
#print axioms ends111

private theorem ends112P0 : ∀ i < 128, Ticket anchor positions 112 (0+i) := by decide +kernel
private theorem ends112P1 : ∀ i < 128, Ticket anchor positions 112 (128+i) := by decide +kernel
private theorem ends112P2 : ∀ i < 81, Ticket anchor positions 112 (256+i) := by decide +kernel
theorem ends112 : ∀ i < 337, Ticket anchor positions 112 (0+i) :=
  (combine ends112P0 (combine ends112P1 ends112P2))
#print axioms ends112

private theorem ends113P0 : ∀ i < 128, Ticket anchor positions 113 (0+i) := by decide +kernel
private theorem ends113P1 : ∀ i < 128, Ticket anchor positions 113 (128+i) := by decide +kernel
private theorem ends113P2 : ∀ i < 78, Ticket anchor positions 113 (256+i) := by decide +kernel
theorem ends113 : ∀ i < 334, Ticket anchor positions 113 (0+i) :=
  (combine ends113P0 (combine ends113P1 ends113P2))
#print axioms ends113

private theorem ends114P0 : ∀ i < 128, Ticket anchor positions 114 (0+i) := by decide +kernel
private theorem ends114P1 : ∀ i < 128, Ticket anchor positions 114 (128+i) := by decide +kernel
private theorem ends114P2 : ∀ i < 67, Ticket anchor positions 114 (256+i) := by decide +kernel
theorem ends114 : ∀ i < 323, Ticket anchor positions 114 (0+i) :=
  (combine ends114P0 (combine ends114P1 ends114P2))
#print axioms ends114

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
