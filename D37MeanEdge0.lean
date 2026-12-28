module
public import D37MeanVertices

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem axis0P0 : ∀ i < 256, Vertex anchor (0+i) := by decide +kernel
private theorem axis0P1 : ∀ i < 256, Vertex anchor (256+i) := by decide +kernel
private theorem axis0P2 : ∀ i < 256, Vertex anchor (512+i) := by decide +kernel
private theorem axis0P3 : ∀ i < 256, Vertex anchor (768+i) := by decide +kernel
private theorem axis0P4 : ∀ i < 256, Vertex anchor (1024+i) := by decide +kernel
private theorem axis0P5 : ∀ i < 256, Vertex anchor (1280+i) := by decide +kernel
private theorem axis0P6 : ∀ i < 256, Vertex anchor (1536+i) := by decide +kernel
private theorem axis0P7 : ∀ i < 256, Vertex anchor (1792+i) := by decide +kernel
private theorem axis0P8 : ∀ i < 256, Vertex anchor (2048+i) := by decide +kernel
private theorem axis0P9 : ∀ i < 256, Vertex anchor (2304+i) := by decide +kernel
private theorem axis0P10 : ∀ i < 256, Vertex anchor (2560+i) := by decide +kernel
private theorem axis0P11 : ∀ i < 256, Vertex anchor (2816+i) := by decide +kernel
private theorem axis0P12 : ∀ i < 256, Vertex anchor (3072+i) := by decide +kernel
private theorem axis0P13 : ∀ i < 256, Vertex anchor (3328+i) := by decide +kernel
private theorem axis0P14 : ∀ i < 256, Vertex anchor (3584+i) := by decide +kernel
private theorem axis0P15 : ∀ i < 256, Vertex anchor (3840+i) := by decide +kernel
theorem axis0 : ∀ i < 4096, Vertex anchor (0+i) :=
  (combine (combine (combine (combine axis0P0 axis0P1) (combine axis0P2 axis0P3)) (combine (combine axis0P4 axis0P5) (combine axis0P6 axis0P7))) (combine (combine (combine axis0P8 axis0P9) (combine axis0P10 axis0P11)) (combine (combine axis0P12 axis0P13) (combine axis0P14 axis0P15))))
#print axioms axis0

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
