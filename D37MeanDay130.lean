module
public import D37MeanPay
public meta import D37MeanPay
public import D37MeanPin130
public meta import D37MeanPin130

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 6000

def book130 : Bundle := eval% makeBook row130
def memo130 := openBook book130
private theorem add130_0 : ∀ i < 256, Advance row130 memo130 (0+i) := by decide +kernel
private theorem add130_256 : ∀ i < 256, Advance row130 memo130 (256+i) := by decide +kernel
private theorem add130_512 : ∀ i < 256, Advance row130 memo130 (512+i) := by decide +kernel
private theorem add130_768 : ∀ i < 256, Advance row130 memo130 (768+i) := by decide +kernel
private theorem add130_1024 : ∀ i < 256, Advance row130 memo130 (1024+i) := by decide +kernel
private theorem add130_1280 : ∀ i < 256, Advance row130 memo130 (1280+i) := by decide +kernel
private theorem add130_1536 : ∀ i < 256, Advance row130 memo130 (1536+i) := by decide +kernel
private theorem add130_1792 : ∀ i < 256, Advance row130 memo130 (1792+i) := by decide +kernel
private theorem add130_2048 : ∀ i < 256, Advance row130 memo130 (2048+i) := by decide +kernel
private theorem add130_2304 : ∀ i < 256, Advance row130 memo130 (2304+i) := by decide +kernel
private theorem add130_2560 : ∀ i < 256, Advance row130 memo130 (2560+i) := by decide +kernel
private theorem add130_2816 : ∀ i < 256, Advance row130 memo130 (2816+i) := by decide +kernel
private theorem add130_3072 : ∀ i < 256, Advance row130 memo130 (3072+i) := by decide +kernel
private theorem add130_3328 : ∀ i < 256, Advance row130 memo130 (3328+i) := by decide +kernel
private theorem add130_3584 : ∀ i < 256, Advance row130 memo130 (3584+i) := by decide +kernel
private theorem add130_3840 : ∀ i < 256, Advance row130 memo130 (3840+i) := by decide +kernel
private theorem add130_4096 : ∀ i < 256, Advance row130 memo130 (4096+i) := by decide +kernel
private theorem add130_4352 : ∀ i < 256, Advance row130 memo130 (4352+i) := by decide +kernel
private theorem add130_4608 : ∀ i < 256, Advance row130 memo130 (4608+i) := by decide +kernel
private theorem add130_4864 : ∀ i < 256, Advance row130 memo130 (4864+i) := by decide +kernel
private theorem add130_5120 : ∀ i < 256, Advance row130 memo130 (5120+i) := by decide +kernel
private theorem add130_5376 : ∀ i < 256, Advance row130 memo130 (5376+i) := by decide +kernel
private theorem add130_5632 : ∀ i < 256, Advance row130 memo130 (5632+i) := by decide +kernel
private theorem add130_5888 : ∀ i < 256, Advance row130 memo130 (5888+i) := by decide +kernel
private theorem add130_6144 : ∀ i < 256, Advance row130 memo130 (6144+i) := by decide +kernel
private theorem add130_6400 : ∀ i < 256, Advance row130 memo130 (6400+i) := by decide +kernel
private theorem add130_6656 : ∀ i < 256, Advance row130 memo130 (6656+i) := by decide +kernel
private theorem add130_6912 : ∀ i < 256, Advance row130 memo130 (6912+i) := by decide +kernel
private theorem add130_7168 : ∀ i < 256, Advance row130 memo130 (7168+i) := by decide +kernel
private theorem add130_7424 : ∀ i < 256, Advance row130 memo130 (7424+i) := by decide +kernel
private theorem add130_7680 : ∀ i < 256, Advance row130 memo130 (7680+i) := by decide +kernel
private theorem add130_7936 : ∀ i < 256, Advance row130 memo130 (7936+i) := by decide +kernel
private theorem add130_8192 : ∀ i < 256, Advance row130 memo130 (8192+i) := by decide +kernel
private theorem add130_8448 : ∀ i < 256, Advance row130 memo130 (8448+i) := by decide +kernel
private theorem add130_8704 : ∀ i < 256, Advance row130 memo130 (8704+i) := by decide +kernel
private theorem add130_8960 : ∀ i < 256, Advance row130 memo130 (8960+i) := by decide +kernel
private theorem add130_9216 : ∀ i < 256, Advance row130 memo130 (9216+i) := by decide +kernel
private theorem add130_9472 : ∀ i < 256, Advance row130 memo130 (9472+i) := by decide +kernel
private theorem add130_9728 : ∀ i < 256, Advance row130 memo130 (9728+i) := by decide +kernel
private theorem add130_9984 : ∀ i < 256, Advance row130 memo130 (9984+i) := by decide +kernel
private theorem add130_10240 : ∀ i < 256, Advance row130 memo130 (10240+i) := by decide +kernel
private theorem add130_10496 : ∀ i < 256, Advance row130 memo130 (10496+i) := by decide +kernel
private theorem add130_10752 : ∀ i < 256, Advance row130 memo130 (10752+i) := by decide +kernel
private theorem add130_11008 : ∀ i < 256, Advance row130 memo130 (11008+i) := by decide +kernel
private theorem add130_11264 : ∀ i < 256, Advance row130 memo130 (11264+i) := by decide +kernel
private theorem add130_11520 : ∀ i < 256, Advance row130 memo130 (11520+i) := by decide +kernel
private theorem add130_11776 : ∀ i < 256, Advance row130 memo130 (11776+i) := by decide +kernel
private theorem add130_12032 : ∀ i < 256, Advance row130 memo130 (12032+i) := by decide +kernel
private theorem add130_12288 : ∀ i < 256, Advance row130 memo130 (12288+i) := by decide +kernel
private theorem add130_12544 : ∀ i < 256, Advance row130 memo130 (12544+i) := by decide +kernel
private theorem add130_12800 : ∀ i < 256, Advance row130 memo130 (12800+i) := by decide +kernel
private theorem add130_13056 : ∀ i < 256, Advance row130 memo130 (13056+i) := by decide +kernel
private theorem add130_13312 : ∀ i < 256, Advance row130 memo130 (13312+i) := by decide +kernel
private theorem add130_13568 : ∀ i < 256, Advance row130 memo130 (13568+i) := by decide +kernel
private theorem add130_13824 : ∀ i < 256, Advance row130 memo130 (13824+i) := by decide +kernel
private theorem add130_14080 : ∀ i < 256, Advance row130 memo130 (14080+i) := by decide +kernel
private theorem acc130 : ∀ i < M, Advance row130 memo130 (0+i) :=
  (combine (combine (combine (combine (combine add130_0 (combine add130_256 add130_512)) (combine (combine add130_768 add130_1024) (combine add130_1280 add130_1536))) (combine (combine add130_1792 (combine add130_2048 add130_2304)) (combine (combine add130_2560 add130_2816) (combine add130_3072 add130_3328)))) (combine (combine (combine add130_3584 (combine add130_3840 add130_4096)) (combine (combine add130_4352 add130_4608) (combine add130_4864 add130_5120))) (combine (combine add130_5376 (combine add130_5632 add130_5888)) (combine (combine add130_6144 add130_6400) (combine add130_6656 add130_6912))))) (combine (combine (combine (combine add130_7168 (combine add130_7424 add130_7680)) (combine (combine add130_7936 add130_8192) (combine add130_8448 add130_8704))) (combine (combine add130_8960 (combine add130_9216 add130_9472)) (combine (combine add130_9728 add130_9984) (combine add130_10240 add130_10496)))) (combine (combine (combine add130_10752 (combine add130_11008 add130_11264)) (combine (combine add130_11520 add130_11776) (combine add130_12032 add130_12288))) (combine (combine add130_12544 (combine add130_12800 add130_13056)) (combine (combine add130_13312 add130_13568) (combine add130_13824 add130_14080))))))

theorem sales130 : Sale row130 130 :=
  accept memo130 (Or.inr ⟨by decide +kernel,acc130⟩) (by decide +kernel) (by decide +kernel)

#print axioms sales130
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
