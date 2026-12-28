module
public import D37MeanVertices

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem axis4096P0 : ∀ i < 256, Vertex anchor (4096+i) := by decide +kernel
private theorem axis4096P1 : ∀ i < 256, Vertex anchor (4352+i) := by decide +kernel
private theorem axis4096P2 : ∀ i < 256, Vertex anchor (4608+i) := by decide +kernel
private theorem axis4096P3 : ∀ i < 256, Vertex anchor (4864+i) := by decide +kernel
private theorem axis4096P4 : ∀ i < 256, Vertex anchor (5120+i) := by decide +kernel
private theorem axis4096P5 : ∀ i < 256, Vertex anchor (5376+i) := by decide +kernel
private theorem axis4096P6 : ∀ i < 256, Vertex anchor (5632+i) := by decide +kernel
private theorem axis4096P7 : ∀ i < 256, Vertex anchor (5888+i) := by decide +kernel
private theorem axis4096P8 : ∀ i < 256, Vertex anchor (6144+i) := by decide +kernel
private theorem axis4096P9 : ∀ i < 256, Vertex anchor (6400+i) := by decide +kernel
private theorem axis4096P10 : ∀ i < 256, Vertex anchor (6656+i) := by decide +kernel
private theorem axis4096P11 : ∀ i < 256, Vertex anchor (6912+i) := by decide +kernel
private theorem axis4096P12 : ∀ i < 256, Vertex anchor (7168+i) := by decide +kernel
private theorem axis4096P13 : ∀ i < 256, Vertex anchor (7424+i) := by decide +kernel
private theorem axis4096P14 : ∀ i < 256, Vertex anchor (7680+i) := by decide +kernel
private theorem axis4096P15 : ∀ i < 256, Vertex anchor (7936+i) := by decide +kernel
theorem axis4096 : ∀ i < 4096, Vertex anchor (4096+i) :=
  (combine (combine (combine (combine axis4096P0 axis4096P1) (combine axis4096P2 axis4096P3)) (combine (combine axis4096P4 axis4096P5) (combine axis4096P6 axis4096P7))) (combine (combine (combine axis4096P8 axis4096P9) (combine axis4096P10 axis4096P11)) (combine (combine axis4096P12 axis4096P13) (combine axis4096P14 axis4096P15))))
#print axioms axis4096

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
