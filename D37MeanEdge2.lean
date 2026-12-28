module
public import D37MeanVertices

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

private theorem axis8192P0 : ∀ i < 256, Vertex anchor (8192+i) := by decide +kernel
private theorem axis8192P1 : ∀ i < 256, Vertex anchor (8448+i) := by decide +kernel
private theorem axis8192P2 : ∀ i < 256, Vertex anchor (8704+i) := by decide +kernel
private theorem axis8192P3 : ∀ i < 256, Vertex anchor (8960+i) := by decide +kernel
private theorem axis8192P4 : ∀ i < 256, Vertex anchor (9216+i) := by decide +kernel
private theorem axis8192P5 : ∀ i < 256, Vertex anchor (9472+i) := by decide +kernel
private theorem axis8192P6 : ∀ i < 256, Vertex anchor (9728+i) := by decide +kernel
private theorem axis8192P7 : ∀ i < 256, Vertex anchor (9984+i) := by decide +kernel
private theorem axis8192P8 : ∀ i < 256, Vertex anchor (10240+i) := by decide +kernel
private theorem axis8192P9 : ∀ i < 256, Vertex anchor (10496+i) := by decide +kernel
private theorem axis8192P10 : ∀ i < 256, Vertex anchor (10752+i) := by decide +kernel
private theorem axis8192P11 : ∀ i < 256, Vertex anchor (11008+i) := by decide +kernel
private theorem axis8192P12 : ∀ i < 256, Vertex anchor (11264+i) := by decide +kernel
private theorem axis8192P13 : ∀ i < 256, Vertex anchor (11520+i) := by decide +kernel
private theorem axis8192P14 : ∀ i < 256, Vertex anchor (11776+i) := by decide +kernel
private theorem axis8192P15 : ∀ i < 256, Vertex anchor (12032+i) := by decide +kernel
theorem axis8192 : ∀ i < 4096, Vertex anchor (8192+i) :=
  (combine (combine (combine (combine axis8192P0 axis8192P1) (combine axis8192P2 axis8192P3)) (combine (combine axis8192P4 axis8192P5) (combine axis8192P6 axis8192P7))) (combine (combine (combine axis8192P8 axis8192P9) (combine axis8192P10 axis8192P11)) (combine (combine axis8192P12 axis8192P13) (combine axis8192P14 axis8192P15))))
#print axioms axis8192

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
