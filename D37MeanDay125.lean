module
public import D37MeanPay
public meta import D37MeanPay
public import D37MeanPin125
public meta import D37MeanPin125

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 6000

def book125 : Bundle := eval% makeBook row125
def memo125 := openBook book125
private theorem add125_0 : ∀ i < 256, Advance row125 memo125 (0+i) := by decide +kernel
private theorem add125_256 : ∀ i < 256, Advance row125 memo125 (256+i) := by decide +kernel
private theorem add125_512 : ∀ i < 256, Advance row125 memo125 (512+i) := by decide +kernel
private theorem add125_768 : ∀ i < 256, Advance row125 memo125 (768+i) := by decide +kernel
private theorem add125_1024 : ∀ i < 256, Advance row125 memo125 (1024+i) := by decide +kernel
private theorem add125_1280 : ∀ i < 256, Advance row125 memo125 (1280+i) := by decide +kernel
private theorem add125_1536 : ∀ i < 256, Advance row125 memo125 (1536+i) := by decide +kernel
private theorem add125_1792 : ∀ i < 256, Advance row125 memo125 (1792+i) := by decide +kernel
private theorem add125_2048 : ∀ i < 256, Advance row125 memo125 (2048+i) := by decide +kernel
private theorem add125_2304 : ∀ i < 256, Advance row125 memo125 (2304+i) := by decide +kernel
private theorem add125_2560 : ∀ i < 256, Advance row125 memo125 (2560+i) := by decide +kernel
private theorem add125_2816 : ∀ i < 256, Advance row125 memo125 (2816+i) := by decide +kernel
private theorem add125_3072 : ∀ i < 256, Advance row125 memo125 (3072+i) := by decide +kernel
private theorem add125_3328 : ∀ i < 256, Advance row125 memo125 (3328+i) := by decide +kernel
private theorem add125_3584 : ∀ i < 256, Advance row125 memo125 (3584+i) := by decide +kernel
private theorem add125_3840 : ∀ i < 256, Advance row125 memo125 (3840+i) := by decide +kernel
private theorem add125_4096 : ∀ i < 256, Advance row125 memo125 (4096+i) := by decide +kernel
private theorem add125_4352 : ∀ i < 256, Advance row125 memo125 (4352+i) := by decide +kernel
private theorem add125_4608 : ∀ i < 256, Advance row125 memo125 (4608+i) := by decide +kernel
private theorem add125_4864 : ∀ i < 256, Advance row125 memo125 (4864+i) := by decide +kernel
private theorem add125_5120 : ∀ i < 256, Advance row125 memo125 (5120+i) := by decide +kernel
private theorem add125_5376 : ∀ i < 256, Advance row125 memo125 (5376+i) := by decide +kernel
private theorem add125_5632 : ∀ i < 256, Advance row125 memo125 (5632+i) := by decide +kernel
private theorem add125_5888 : ∀ i < 256, Advance row125 memo125 (5888+i) := by decide +kernel
private theorem add125_6144 : ∀ i < 256, Advance row125 memo125 (6144+i) := by decide +kernel
private theorem add125_6400 : ∀ i < 256, Advance row125 memo125 (6400+i) := by decide +kernel
private theorem add125_6656 : ∀ i < 256, Advance row125 memo125 (6656+i) := by decide +kernel
private theorem add125_6912 : ∀ i < 256, Advance row125 memo125 (6912+i) := by decide +kernel
private theorem add125_7168 : ∀ i < 256, Advance row125 memo125 (7168+i) := by decide +kernel
private theorem add125_7424 : ∀ i < 256, Advance row125 memo125 (7424+i) := by decide +kernel
private theorem add125_7680 : ∀ i < 256, Advance row125 memo125 (7680+i) := by decide +kernel
private theorem add125_7936 : ∀ i < 256, Advance row125 memo125 (7936+i) := by decide +kernel
private theorem add125_8192 : ∀ i < 256, Advance row125 memo125 (8192+i) := by decide +kernel
private theorem add125_8448 : ∀ i < 256, Advance row125 memo125 (8448+i) := by decide +kernel
private theorem add125_8704 : ∀ i < 256, Advance row125 memo125 (8704+i) := by decide +kernel
private theorem add125_8960 : ∀ i < 256, Advance row125 memo125 (8960+i) := by decide +kernel
private theorem add125_9216 : ∀ i < 256, Advance row125 memo125 (9216+i) := by decide +kernel
private theorem add125_9472 : ∀ i < 256, Advance row125 memo125 (9472+i) := by decide +kernel
private theorem add125_9728 : ∀ i < 256, Advance row125 memo125 (9728+i) := by decide +kernel
private theorem add125_9984 : ∀ i < 256, Advance row125 memo125 (9984+i) := by decide +kernel
private theorem add125_10240 : ∀ i < 256, Advance row125 memo125 (10240+i) := by decide +kernel
private theorem add125_10496 : ∀ i < 256, Advance row125 memo125 (10496+i) := by decide +kernel
private theorem add125_10752 : ∀ i < 256, Advance row125 memo125 (10752+i) := by decide +kernel
private theorem add125_11008 : ∀ i < 256, Advance row125 memo125 (11008+i) := by decide +kernel
private theorem add125_11264 : ∀ i < 256, Advance row125 memo125 (11264+i) := by decide +kernel
private theorem add125_11520 : ∀ i < 256, Advance row125 memo125 (11520+i) := by decide +kernel
private theorem add125_11776 : ∀ i < 256, Advance row125 memo125 (11776+i) := by decide +kernel
private theorem add125_12032 : ∀ i < 256, Advance row125 memo125 (12032+i) := by decide +kernel
private theorem add125_12288 : ∀ i < 256, Advance row125 memo125 (12288+i) := by decide +kernel
private theorem add125_12544 : ∀ i < 256, Advance row125 memo125 (12544+i) := by decide +kernel
private theorem add125_12800 : ∀ i < 256, Advance row125 memo125 (12800+i) := by decide +kernel
private theorem add125_13056 : ∀ i < 256, Advance row125 memo125 (13056+i) := by decide +kernel
private theorem add125_13312 : ∀ i < 256, Advance row125 memo125 (13312+i) := by decide +kernel
private theorem add125_13568 : ∀ i < 256, Advance row125 memo125 (13568+i) := by decide +kernel
private theorem add125_13824 : ∀ i < 256, Advance row125 memo125 (13824+i) := by decide +kernel
private theorem add125_14080 : ∀ i < 256, Advance row125 memo125 (14080+i) := by decide +kernel
private theorem acc125 : ∀ i < M, Advance row125 memo125 (0+i) :=
  (combine (combine (combine (combine (combine add125_0 (combine add125_256 add125_512)) (combine (combine add125_768 add125_1024) (combine add125_1280 add125_1536))) (combine (combine add125_1792 (combine add125_2048 add125_2304)) (combine (combine add125_2560 add125_2816) (combine add125_3072 add125_3328)))) (combine (combine (combine add125_3584 (combine add125_3840 add125_4096)) (combine (combine add125_4352 add125_4608) (combine add125_4864 add125_5120))) (combine (combine add125_5376 (combine add125_5632 add125_5888)) (combine (combine add125_6144 add125_6400) (combine add125_6656 add125_6912))))) (combine (combine (combine (combine add125_7168 (combine add125_7424 add125_7680)) (combine (combine add125_7936 add125_8192) (combine add125_8448 add125_8704))) (combine (combine add125_8960 (combine add125_9216 add125_9472)) (combine (combine add125_9728 add125_9984) (combine add125_10240 add125_10496)))) (combine (combine (combine add125_10752 (combine add125_11008 add125_11264)) (combine (combine add125_11520 add125_11776) (combine add125_12032 add125_12288))) (combine (combine add125_12544 (combine add125_12800 add125_13056)) (combine (combine add125_13312 add125_13568) (combine add125_13824 add125_14080))))))

theorem sales125 : Sale row125 125 :=
  accept memo125 (Or.inr ⟨by decide +kernel,acc125⟩) (by decide +kernel) (by decide +kernel)

#print axioms sales125
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
