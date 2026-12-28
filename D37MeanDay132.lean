module
public import D37MeanPay
public meta import D37MeanPay
public import D37MeanPin132
public meta import D37MeanPin132

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 6000

def book132 : Bundle := eval% makeBook row132
def memo132 := openBook book132
private theorem add132_0 : ∀ i < 256, Advance row132 memo132 (0+i) := by decide +kernel
private theorem add132_256 : ∀ i < 256, Advance row132 memo132 (256+i) := by decide +kernel
private theorem add132_512 : ∀ i < 256, Advance row132 memo132 (512+i) := by decide +kernel
private theorem add132_768 : ∀ i < 256, Advance row132 memo132 (768+i) := by decide +kernel
private theorem add132_1024 : ∀ i < 256, Advance row132 memo132 (1024+i) := by decide +kernel
private theorem add132_1280 : ∀ i < 256, Advance row132 memo132 (1280+i) := by decide +kernel
private theorem add132_1536 : ∀ i < 256, Advance row132 memo132 (1536+i) := by decide +kernel
private theorem add132_1792 : ∀ i < 256, Advance row132 memo132 (1792+i) := by decide +kernel
private theorem add132_2048 : ∀ i < 256, Advance row132 memo132 (2048+i) := by decide +kernel
private theorem add132_2304 : ∀ i < 256, Advance row132 memo132 (2304+i) := by decide +kernel
private theorem add132_2560 : ∀ i < 256, Advance row132 memo132 (2560+i) := by decide +kernel
private theorem add132_2816 : ∀ i < 256, Advance row132 memo132 (2816+i) := by decide +kernel
private theorem add132_3072 : ∀ i < 256, Advance row132 memo132 (3072+i) := by decide +kernel
private theorem add132_3328 : ∀ i < 256, Advance row132 memo132 (3328+i) := by decide +kernel
private theorem add132_3584 : ∀ i < 256, Advance row132 memo132 (3584+i) := by decide +kernel
private theorem add132_3840 : ∀ i < 256, Advance row132 memo132 (3840+i) := by decide +kernel
private theorem add132_4096 : ∀ i < 256, Advance row132 memo132 (4096+i) := by decide +kernel
private theorem add132_4352 : ∀ i < 256, Advance row132 memo132 (4352+i) := by decide +kernel
private theorem add132_4608 : ∀ i < 256, Advance row132 memo132 (4608+i) := by decide +kernel
private theorem add132_4864 : ∀ i < 256, Advance row132 memo132 (4864+i) := by decide +kernel
private theorem add132_5120 : ∀ i < 256, Advance row132 memo132 (5120+i) := by decide +kernel
private theorem add132_5376 : ∀ i < 256, Advance row132 memo132 (5376+i) := by decide +kernel
private theorem add132_5632 : ∀ i < 256, Advance row132 memo132 (5632+i) := by decide +kernel
private theorem add132_5888 : ∀ i < 256, Advance row132 memo132 (5888+i) := by decide +kernel
private theorem add132_6144 : ∀ i < 256, Advance row132 memo132 (6144+i) := by decide +kernel
private theorem add132_6400 : ∀ i < 256, Advance row132 memo132 (6400+i) := by decide +kernel
private theorem add132_6656 : ∀ i < 256, Advance row132 memo132 (6656+i) := by decide +kernel
private theorem add132_6912 : ∀ i < 256, Advance row132 memo132 (6912+i) := by decide +kernel
private theorem add132_7168 : ∀ i < 256, Advance row132 memo132 (7168+i) := by decide +kernel
private theorem add132_7424 : ∀ i < 256, Advance row132 memo132 (7424+i) := by decide +kernel
private theorem add132_7680 : ∀ i < 256, Advance row132 memo132 (7680+i) := by decide +kernel
private theorem add132_7936 : ∀ i < 256, Advance row132 memo132 (7936+i) := by decide +kernel
private theorem add132_8192 : ∀ i < 256, Advance row132 memo132 (8192+i) := by decide +kernel
private theorem add132_8448 : ∀ i < 256, Advance row132 memo132 (8448+i) := by decide +kernel
private theorem add132_8704 : ∀ i < 256, Advance row132 memo132 (8704+i) := by decide +kernel
private theorem add132_8960 : ∀ i < 256, Advance row132 memo132 (8960+i) := by decide +kernel
private theorem add132_9216 : ∀ i < 256, Advance row132 memo132 (9216+i) := by decide +kernel
private theorem add132_9472 : ∀ i < 256, Advance row132 memo132 (9472+i) := by decide +kernel
private theorem add132_9728 : ∀ i < 256, Advance row132 memo132 (9728+i) := by decide +kernel
private theorem add132_9984 : ∀ i < 256, Advance row132 memo132 (9984+i) := by decide +kernel
private theorem add132_10240 : ∀ i < 256, Advance row132 memo132 (10240+i) := by decide +kernel
private theorem add132_10496 : ∀ i < 256, Advance row132 memo132 (10496+i) := by decide +kernel
private theorem add132_10752 : ∀ i < 256, Advance row132 memo132 (10752+i) := by decide +kernel
private theorem add132_11008 : ∀ i < 256, Advance row132 memo132 (11008+i) := by decide +kernel
private theorem add132_11264 : ∀ i < 256, Advance row132 memo132 (11264+i) := by decide +kernel
private theorem add132_11520 : ∀ i < 256, Advance row132 memo132 (11520+i) := by decide +kernel
private theorem add132_11776 : ∀ i < 256, Advance row132 memo132 (11776+i) := by decide +kernel
private theorem add132_12032 : ∀ i < 256, Advance row132 memo132 (12032+i) := by decide +kernel
private theorem add132_12288 : ∀ i < 256, Advance row132 memo132 (12288+i) := by decide +kernel
private theorem add132_12544 : ∀ i < 256, Advance row132 memo132 (12544+i) := by decide +kernel
private theorem add132_12800 : ∀ i < 256, Advance row132 memo132 (12800+i) := by decide +kernel
private theorem add132_13056 : ∀ i < 256, Advance row132 memo132 (13056+i) := by decide +kernel
private theorem add132_13312 : ∀ i < 256, Advance row132 memo132 (13312+i) := by decide +kernel
private theorem add132_13568 : ∀ i < 256, Advance row132 memo132 (13568+i) := by decide +kernel
private theorem add132_13824 : ∀ i < 256, Advance row132 memo132 (13824+i) := by decide +kernel
private theorem add132_14080 : ∀ i < 256, Advance row132 memo132 (14080+i) := by decide +kernel
private theorem acc132 : ∀ i < M, Advance row132 memo132 (0+i) :=
  (combine (combine (combine (combine (combine add132_0 (combine add132_256 add132_512)) (combine (combine add132_768 add132_1024) (combine add132_1280 add132_1536))) (combine (combine add132_1792 (combine add132_2048 add132_2304)) (combine (combine add132_2560 add132_2816) (combine add132_3072 add132_3328)))) (combine (combine (combine add132_3584 (combine add132_3840 add132_4096)) (combine (combine add132_4352 add132_4608) (combine add132_4864 add132_5120))) (combine (combine add132_5376 (combine add132_5632 add132_5888)) (combine (combine add132_6144 add132_6400) (combine add132_6656 add132_6912))))) (combine (combine (combine (combine add132_7168 (combine add132_7424 add132_7680)) (combine (combine add132_7936 add132_8192) (combine add132_8448 add132_8704))) (combine (combine add132_8960 (combine add132_9216 add132_9472)) (combine (combine add132_9728 add132_9984) (combine add132_10240 add132_10496)))) (combine (combine (combine add132_10752 (combine add132_11008 add132_11264)) (combine (combine add132_11520 add132_11776) (combine add132_12032 add132_12288))) (combine (combine add132_12544 (combine add132_12800 add132_13056)) (combine (combine add132_13312 add132_13568) (combine add132_13824 add132_14080))))))

theorem sales132 : Sale row132 132 :=
  accept memo132 (Or.inr ⟨by decide +kernel,acc132⟩) (by decide +kernel) (by decide +kernel)

#print axioms sales132
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
