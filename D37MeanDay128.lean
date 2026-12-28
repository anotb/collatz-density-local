module
public import D37MeanPay
public meta import D37MeanPay
public import D37MeanPin128
public meta import D37MeanPin128

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 6000

def book128 : Bundle := eval% makeBook row128
def memo128 := openBook book128
private theorem add128_0 : ∀ i < 256, Advance row128 memo128 (0+i) := by decide +kernel
private theorem add128_256 : ∀ i < 256, Advance row128 memo128 (256+i) := by decide +kernel
private theorem add128_512 : ∀ i < 256, Advance row128 memo128 (512+i) := by decide +kernel
private theorem add128_768 : ∀ i < 256, Advance row128 memo128 (768+i) := by decide +kernel
private theorem add128_1024 : ∀ i < 256, Advance row128 memo128 (1024+i) := by decide +kernel
private theorem add128_1280 : ∀ i < 256, Advance row128 memo128 (1280+i) := by decide +kernel
private theorem add128_1536 : ∀ i < 256, Advance row128 memo128 (1536+i) := by decide +kernel
private theorem add128_1792 : ∀ i < 256, Advance row128 memo128 (1792+i) := by decide +kernel
private theorem add128_2048 : ∀ i < 256, Advance row128 memo128 (2048+i) := by decide +kernel
private theorem add128_2304 : ∀ i < 256, Advance row128 memo128 (2304+i) := by decide +kernel
private theorem add128_2560 : ∀ i < 256, Advance row128 memo128 (2560+i) := by decide +kernel
private theorem add128_2816 : ∀ i < 256, Advance row128 memo128 (2816+i) := by decide +kernel
private theorem add128_3072 : ∀ i < 256, Advance row128 memo128 (3072+i) := by decide +kernel
private theorem add128_3328 : ∀ i < 256, Advance row128 memo128 (3328+i) := by decide +kernel
private theorem add128_3584 : ∀ i < 256, Advance row128 memo128 (3584+i) := by decide +kernel
private theorem add128_3840 : ∀ i < 256, Advance row128 memo128 (3840+i) := by decide +kernel
private theorem add128_4096 : ∀ i < 256, Advance row128 memo128 (4096+i) := by decide +kernel
private theorem add128_4352 : ∀ i < 256, Advance row128 memo128 (4352+i) := by decide +kernel
private theorem add128_4608 : ∀ i < 256, Advance row128 memo128 (4608+i) := by decide +kernel
private theorem add128_4864 : ∀ i < 256, Advance row128 memo128 (4864+i) := by decide +kernel
private theorem add128_5120 : ∀ i < 256, Advance row128 memo128 (5120+i) := by decide +kernel
private theorem add128_5376 : ∀ i < 256, Advance row128 memo128 (5376+i) := by decide +kernel
private theorem add128_5632 : ∀ i < 256, Advance row128 memo128 (5632+i) := by decide +kernel
private theorem add128_5888 : ∀ i < 256, Advance row128 memo128 (5888+i) := by decide +kernel
private theorem add128_6144 : ∀ i < 256, Advance row128 memo128 (6144+i) := by decide +kernel
private theorem add128_6400 : ∀ i < 256, Advance row128 memo128 (6400+i) := by decide +kernel
private theorem add128_6656 : ∀ i < 256, Advance row128 memo128 (6656+i) := by decide +kernel
private theorem add128_6912 : ∀ i < 256, Advance row128 memo128 (6912+i) := by decide +kernel
private theorem add128_7168 : ∀ i < 256, Advance row128 memo128 (7168+i) := by decide +kernel
private theorem add128_7424 : ∀ i < 256, Advance row128 memo128 (7424+i) := by decide +kernel
private theorem add128_7680 : ∀ i < 256, Advance row128 memo128 (7680+i) := by decide +kernel
private theorem add128_7936 : ∀ i < 256, Advance row128 memo128 (7936+i) := by decide +kernel
private theorem add128_8192 : ∀ i < 256, Advance row128 memo128 (8192+i) := by decide +kernel
private theorem add128_8448 : ∀ i < 256, Advance row128 memo128 (8448+i) := by decide +kernel
private theorem add128_8704 : ∀ i < 256, Advance row128 memo128 (8704+i) := by decide +kernel
private theorem add128_8960 : ∀ i < 256, Advance row128 memo128 (8960+i) := by decide +kernel
private theorem add128_9216 : ∀ i < 256, Advance row128 memo128 (9216+i) := by decide +kernel
private theorem add128_9472 : ∀ i < 256, Advance row128 memo128 (9472+i) := by decide +kernel
private theorem add128_9728 : ∀ i < 256, Advance row128 memo128 (9728+i) := by decide +kernel
private theorem add128_9984 : ∀ i < 256, Advance row128 memo128 (9984+i) := by decide +kernel
private theorem add128_10240 : ∀ i < 256, Advance row128 memo128 (10240+i) := by decide +kernel
private theorem add128_10496 : ∀ i < 256, Advance row128 memo128 (10496+i) := by decide +kernel
private theorem add128_10752 : ∀ i < 256, Advance row128 memo128 (10752+i) := by decide +kernel
private theorem add128_11008 : ∀ i < 256, Advance row128 memo128 (11008+i) := by decide +kernel
private theorem add128_11264 : ∀ i < 256, Advance row128 memo128 (11264+i) := by decide +kernel
private theorem add128_11520 : ∀ i < 256, Advance row128 memo128 (11520+i) := by decide +kernel
private theorem add128_11776 : ∀ i < 256, Advance row128 memo128 (11776+i) := by decide +kernel
private theorem add128_12032 : ∀ i < 256, Advance row128 memo128 (12032+i) := by decide +kernel
private theorem add128_12288 : ∀ i < 256, Advance row128 memo128 (12288+i) := by decide +kernel
private theorem add128_12544 : ∀ i < 256, Advance row128 memo128 (12544+i) := by decide +kernel
private theorem add128_12800 : ∀ i < 256, Advance row128 memo128 (12800+i) := by decide +kernel
private theorem add128_13056 : ∀ i < 256, Advance row128 memo128 (13056+i) := by decide +kernel
private theorem add128_13312 : ∀ i < 256, Advance row128 memo128 (13312+i) := by decide +kernel
private theorem add128_13568 : ∀ i < 256, Advance row128 memo128 (13568+i) := by decide +kernel
private theorem add128_13824 : ∀ i < 256, Advance row128 memo128 (13824+i) := by decide +kernel
private theorem add128_14080 : ∀ i < 256, Advance row128 memo128 (14080+i) := by decide +kernel
private theorem acc128 : ∀ i < M, Advance row128 memo128 (0+i) :=
  (combine (combine (combine (combine (combine add128_0 (combine add128_256 add128_512)) (combine (combine add128_768 add128_1024) (combine add128_1280 add128_1536))) (combine (combine add128_1792 (combine add128_2048 add128_2304)) (combine (combine add128_2560 add128_2816) (combine add128_3072 add128_3328)))) (combine (combine (combine add128_3584 (combine add128_3840 add128_4096)) (combine (combine add128_4352 add128_4608) (combine add128_4864 add128_5120))) (combine (combine add128_5376 (combine add128_5632 add128_5888)) (combine (combine add128_6144 add128_6400) (combine add128_6656 add128_6912))))) (combine (combine (combine (combine add128_7168 (combine add128_7424 add128_7680)) (combine (combine add128_7936 add128_8192) (combine add128_8448 add128_8704))) (combine (combine add128_8960 (combine add128_9216 add128_9472)) (combine (combine add128_9728 add128_9984) (combine add128_10240 add128_10496)))) (combine (combine (combine add128_10752 (combine add128_11008 add128_11264)) (combine (combine add128_11520 add128_11776) (combine add128_12032 add128_12288))) (combine (combine add128_12544 (combine add128_12800 add128_13056)) (combine (combine add128_13312 add128_13568) (combine add128_13824 add128_14080))))))

theorem sales128 : Sale row128 128 :=
  accept memo128 (Or.inr ⟨by decide +kernel,acc128⟩) (by decide +kernel) (by decide +kernel)

#print axioms sales128
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
