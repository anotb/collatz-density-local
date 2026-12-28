module
public import D37MeanPay
public meta import D37MeanPay
public import D37MeanPin127
public meta import D37MeanPin127

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 6000

def book127 : Bundle := eval% makeBook row127
def memo127 := openBook book127
private theorem add127_0 : ∀ i < 256, Advance row127 memo127 (0+i) := by decide +kernel
private theorem add127_256 : ∀ i < 256, Advance row127 memo127 (256+i) := by decide +kernel
private theorem add127_512 : ∀ i < 256, Advance row127 memo127 (512+i) := by decide +kernel
private theorem add127_768 : ∀ i < 256, Advance row127 memo127 (768+i) := by decide +kernel
private theorem add127_1024 : ∀ i < 256, Advance row127 memo127 (1024+i) := by decide +kernel
private theorem add127_1280 : ∀ i < 256, Advance row127 memo127 (1280+i) := by decide +kernel
private theorem add127_1536 : ∀ i < 256, Advance row127 memo127 (1536+i) := by decide +kernel
private theorem add127_1792 : ∀ i < 256, Advance row127 memo127 (1792+i) := by decide +kernel
private theorem add127_2048 : ∀ i < 256, Advance row127 memo127 (2048+i) := by decide +kernel
private theorem add127_2304 : ∀ i < 256, Advance row127 memo127 (2304+i) := by decide +kernel
private theorem add127_2560 : ∀ i < 256, Advance row127 memo127 (2560+i) := by decide +kernel
private theorem add127_2816 : ∀ i < 256, Advance row127 memo127 (2816+i) := by decide +kernel
private theorem add127_3072 : ∀ i < 256, Advance row127 memo127 (3072+i) := by decide +kernel
private theorem add127_3328 : ∀ i < 256, Advance row127 memo127 (3328+i) := by decide +kernel
private theorem add127_3584 : ∀ i < 256, Advance row127 memo127 (3584+i) := by decide +kernel
private theorem add127_3840 : ∀ i < 256, Advance row127 memo127 (3840+i) := by decide +kernel
private theorem add127_4096 : ∀ i < 256, Advance row127 memo127 (4096+i) := by decide +kernel
private theorem add127_4352 : ∀ i < 256, Advance row127 memo127 (4352+i) := by decide +kernel
private theorem add127_4608 : ∀ i < 256, Advance row127 memo127 (4608+i) := by decide +kernel
private theorem add127_4864 : ∀ i < 256, Advance row127 memo127 (4864+i) := by decide +kernel
private theorem add127_5120 : ∀ i < 256, Advance row127 memo127 (5120+i) := by decide +kernel
private theorem add127_5376 : ∀ i < 256, Advance row127 memo127 (5376+i) := by decide +kernel
private theorem add127_5632 : ∀ i < 256, Advance row127 memo127 (5632+i) := by decide +kernel
private theorem add127_5888 : ∀ i < 256, Advance row127 memo127 (5888+i) := by decide +kernel
private theorem add127_6144 : ∀ i < 256, Advance row127 memo127 (6144+i) := by decide +kernel
private theorem add127_6400 : ∀ i < 256, Advance row127 memo127 (6400+i) := by decide +kernel
private theorem add127_6656 : ∀ i < 256, Advance row127 memo127 (6656+i) := by decide +kernel
private theorem add127_6912 : ∀ i < 256, Advance row127 memo127 (6912+i) := by decide +kernel
private theorem add127_7168 : ∀ i < 256, Advance row127 memo127 (7168+i) := by decide +kernel
private theorem add127_7424 : ∀ i < 256, Advance row127 memo127 (7424+i) := by decide +kernel
private theorem add127_7680 : ∀ i < 256, Advance row127 memo127 (7680+i) := by decide +kernel
private theorem add127_7936 : ∀ i < 256, Advance row127 memo127 (7936+i) := by decide +kernel
private theorem add127_8192 : ∀ i < 256, Advance row127 memo127 (8192+i) := by decide +kernel
private theorem add127_8448 : ∀ i < 256, Advance row127 memo127 (8448+i) := by decide +kernel
private theorem add127_8704 : ∀ i < 256, Advance row127 memo127 (8704+i) := by decide +kernel
private theorem add127_8960 : ∀ i < 256, Advance row127 memo127 (8960+i) := by decide +kernel
private theorem add127_9216 : ∀ i < 256, Advance row127 memo127 (9216+i) := by decide +kernel
private theorem add127_9472 : ∀ i < 256, Advance row127 memo127 (9472+i) := by decide +kernel
private theorem add127_9728 : ∀ i < 256, Advance row127 memo127 (9728+i) := by decide +kernel
private theorem add127_9984 : ∀ i < 256, Advance row127 memo127 (9984+i) := by decide +kernel
private theorem add127_10240 : ∀ i < 256, Advance row127 memo127 (10240+i) := by decide +kernel
private theorem add127_10496 : ∀ i < 256, Advance row127 memo127 (10496+i) := by decide +kernel
private theorem add127_10752 : ∀ i < 256, Advance row127 memo127 (10752+i) := by decide +kernel
private theorem add127_11008 : ∀ i < 256, Advance row127 memo127 (11008+i) := by decide +kernel
private theorem add127_11264 : ∀ i < 256, Advance row127 memo127 (11264+i) := by decide +kernel
private theorem add127_11520 : ∀ i < 256, Advance row127 memo127 (11520+i) := by decide +kernel
private theorem add127_11776 : ∀ i < 256, Advance row127 memo127 (11776+i) := by decide +kernel
private theorem add127_12032 : ∀ i < 256, Advance row127 memo127 (12032+i) := by decide +kernel
private theorem add127_12288 : ∀ i < 256, Advance row127 memo127 (12288+i) := by decide +kernel
private theorem add127_12544 : ∀ i < 256, Advance row127 memo127 (12544+i) := by decide +kernel
private theorem add127_12800 : ∀ i < 256, Advance row127 memo127 (12800+i) := by decide +kernel
private theorem add127_13056 : ∀ i < 256, Advance row127 memo127 (13056+i) := by decide +kernel
private theorem add127_13312 : ∀ i < 256, Advance row127 memo127 (13312+i) := by decide +kernel
private theorem add127_13568 : ∀ i < 256, Advance row127 memo127 (13568+i) := by decide +kernel
private theorem add127_13824 : ∀ i < 256, Advance row127 memo127 (13824+i) := by decide +kernel
private theorem add127_14080 : ∀ i < 256, Advance row127 memo127 (14080+i) := by decide +kernel
private theorem acc127 : ∀ i < M, Advance row127 memo127 (0+i) :=
  (combine (combine (combine (combine (combine add127_0 (combine add127_256 add127_512)) (combine (combine add127_768 add127_1024) (combine add127_1280 add127_1536))) (combine (combine add127_1792 (combine add127_2048 add127_2304)) (combine (combine add127_2560 add127_2816) (combine add127_3072 add127_3328)))) (combine (combine (combine add127_3584 (combine add127_3840 add127_4096)) (combine (combine add127_4352 add127_4608) (combine add127_4864 add127_5120))) (combine (combine add127_5376 (combine add127_5632 add127_5888)) (combine (combine add127_6144 add127_6400) (combine add127_6656 add127_6912))))) (combine (combine (combine (combine add127_7168 (combine add127_7424 add127_7680)) (combine (combine add127_7936 add127_8192) (combine add127_8448 add127_8704))) (combine (combine add127_8960 (combine add127_9216 add127_9472)) (combine (combine add127_9728 add127_9984) (combine add127_10240 add127_10496)))) (combine (combine (combine add127_10752 (combine add127_11008 add127_11264)) (combine (combine add127_11520 add127_11776) (combine add127_12032 add127_12288))) (combine (combine add127_12544 (combine add127_12800 add127_13056)) (combine (combine add127_13312 add127_13568) (combine add127_13824 add127_14080))))))

theorem sales127 : Sale row127 127 :=
  accept memo127 (Or.inr ⟨by decide +kernel,acc127⟩) (by decide +kernel) (by decide +kernel)

#print axioms sales127
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
