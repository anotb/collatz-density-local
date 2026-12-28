module
public import D37MeanVertices

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem axis12288P0 : ∀ i < 256, Vertex anchor (12288+i) := by decide +kernel
private theorem axis12288P1 : ∀ i < 256, Vertex anchor (12544+i) := by decide +kernel
private theorem axis12288P2 : ∀ i < 256, Vertex anchor (12800+i) := by decide +kernel
private theorem axis12288P3 : ∀ i < 256, Vertex anchor (13056+i) := by decide +kernel
private theorem axis12288P4 : ∀ i < 256, Vertex anchor (13312+i) := by decide +kernel
private theorem axis12288P5 : ∀ i < 256, Vertex anchor (13568+i) := by decide +kernel
private theorem axis12288P6 : ∀ i < 256, Vertex anchor (13824+i) := by decide +kernel
private theorem axis12288P7 : ∀ i < 256, Vertex anchor (14080+i) := by decide +kernel
private theorem axis12288P8 : ∀ i < 1, Vertex anchor (14336+i) := by decide +kernel
theorem axis12288 : ∀ i < 2049, Vertex anchor (12288+i) :=
  (combine (combine (combine axis12288P0 axis12288P1) (combine axis12288P2 axis12288P3)) (combine (combine axis12288P4 axis12288P5) (combine axis12288P6 (combine axis12288P7 axis12288P8))))
#print axioms axis12288

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
