module

public import Level.Count.Selection.ProfileOptimizedData
public import Level.Count.Selection.ProfileAngular
public import Level.Count.Selection.ProfileRecurrence
public import Level.Count.Lift.LiftOptimized

/-!
# Exact integer certificates for the R114 H107 schedule of 1,160 profiles

Each block checks the original packed profile words against the
corresponding prefix, suffix and high-window offers.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss.OptimizedWindows

open LiftReplay

def Slice (lo hi : ℕ) : Prop := ∀ i : ℕ, lo ≤ i → i < hi →
    Cover.test (bits Optimized.packedProfiles (72 * i) 72) (optimizedOffer i) = true

theorem Slice.of_scan {lo n : ℕ}
    (h : Cover.scan Optimized.packedProfiles optimizedOffer lo n = true) : Slice lo (lo + n) := by
  intro i hi hi'
  unfold Cover.scan at h
  have ht := checkBelow_sound (i := i - lo) h (by omega)
  simpa only [Nat.add_sub_of_le hi] using ht

theorem Slice.join {a b c : ℕ} (hab : Slice a b) (hbc : Slice b c) : Slice a c := by
  intro i hi hi'
  rcases lt_or_ge i b with his|his
  · exact hab i hi his
  exact hbc i his hi'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_0 : Slice 0 16 :=
  Slice.of_scan (lo := 0) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_16 : Slice 16 32 :=
  Slice.of_scan (lo := 16) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_32 : Slice 32 48 :=
  Slice.of_scan (lo := 32) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_48 : Slice 48 64 :=
  Slice.of_scan (lo := 48) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_64 : Slice 64 80 :=
  Slice.of_scan (lo := 64) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_80 : Slice 80 96 :=
  Slice.of_scan (lo := 80) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_96 : Slice 96 112 :=
  Slice.of_scan (lo := 96) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_112 : Slice 112 128 :=
  Slice.of_scan (lo := 112) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_128 : Slice 128 144 :=
  Slice.of_scan (lo := 128) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_144 : Slice 144 160 :=
  Slice.of_scan (lo := 144) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_160 : Slice 160 176 :=
  Slice.of_scan (lo := 160) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_176 : Slice 176 192 :=
  Slice.of_scan (lo := 176) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_192 : Slice 192 208 :=
  Slice.of_scan (lo := 192) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_208 : Slice 208 224 :=
  Slice.of_scan (lo := 208) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_224 : Slice 224 240 :=
  Slice.of_scan (lo := 224) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_240 : Slice 240 256 :=
  Slice.of_scan (lo := 240) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_256 : Slice 256 272 :=
  Slice.of_scan (lo := 256) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_272 : Slice 272 288 :=
  Slice.of_scan (lo := 272) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_288 : Slice 288 304 :=
  Slice.of_scan (lo := 288) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_304 : Slice 304 320 :=
  Slice.of_scan (lo := 304) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_320 : Slice 320 336 :=
  Slice.of_scan (lo := 320) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_336 : Slice 336 352 :=
  Slice.of_scan (lo := 336) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_352 : Slice 352 368 :=
  Slice.of_scan (lo := 352) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_368 : Slice 368 384 :=
  Slice.of_scan (lo := 368) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_384 : Slice 384 400 :=
  Slice.of_scan (lo := 384) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_400 : Slice 400 416 :=
  Slice.of_scan (lo := 400) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_416 : Slice 416 432 :=
  Slice.of_scan (lo := 416) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_432 : Slice 432 448 :=
  Slice.of_scan (lo := 432) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_448 : Slice 448 464 :=
  Slice.of_scan (lo := 448) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_464 : Slice 464 480 :=
  Slice.of_scan (lo := 464) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_480 : Slice 480 496 :=
  Slice.of_scan (lo := 480) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_496 : Slice 496 512 :=
  Slice.of_scan (lo := 496) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_512 : Slice 512 528 :=
  Slice.of_scan (lo := 512) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_528 : Slice 528 544 :=
  Slice.of_scan (lo := 528) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_544 : Slice 544 560 :=
  Slice.of_scan (lo := 544) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_560 : Slice 560 576 :=
  Slice.of_scan (lo := 560) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_576 : Slice 576 592 :=
  Slice.of_scan (lo := 576) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_592 : Slice 592 608 :=
  Slice.of_scan (lo := 592) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_608 : Slice 608 624 :=
  Slice.of_scan (lo := 608) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_624 : Slice 624 640 :=
  Slice.of_scan (lo := 624) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_640 : Slice 640 656 :=
  Slice.of_scan (lo := 640) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_656 : Slice 656 672 :=
  Slice.of_scan (lo := 656) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_672 : Slice 672 688 :=
  Slice.of_scan (lo := 672) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_688 : Slice 688 704 :=
  Slice.of_scan (lo := 688) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_704 : Slice 704 720 :=
  Slice.of_scan (lo := 704) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_720 : Slice 720 736 :=
  Slice.of_scan (lo := 720) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_736 : Slice 736 752 :=
  Slice.of_scan (lo := 736) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_752 : Slice 752 768 :=
  Slice.of_scan (lo := 752) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_768 : Slice 768 784 :=
  Slice.of_scan (lo := 768) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_784 : Slice 784 800 :=
  Slice.of_scan (lo := 784) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_800 : Slice 800 816 :=
  Slice.of_scan (lo := 800) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_816 : Slice 816 832 :=
  Slice.of_scan (lo := 816) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_832 : Slice 832 848 :=
  Slice.of_scan (lo := 832) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_848 : Slice 848 864 :=
  Slice.of_scan (lo := 848) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_864 : Slice 864 880 :=
  Slice.of_scan (lo := 864) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_880 : Slice 880 896 :=
  Slice.of_scan (lo := 880) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_896 : Slice 896 912 :=
  Slice.of_scan (lo := 896) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_912 : Slice 912 928 :=
  Slice.of_scan (lo := 912) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_928 : Slice 928 944 :=
  Slice.of_scan (lo := 928) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_944 : Slice 944 960 :=
  Slice.of_scan (lo := 944) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_960 : Slice 960 976 :=
  Slice.of_scan (lo := 960) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_976 : Slice 976 992 :=
  Slice.of_scan (lo := 976) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_992 : Slice 992 1008 :=
  Slice.of_scan (lo := 992) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_1008 : Slice 1008 1024 :=
  Slice.of_scan (lo := 1008) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_1024 : Slice 1024 1040 :=
  Slice.of_scan (lo := 1024) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_1040 : Slice 1040 1056 :=
  Slice.of_scan (lo := 1040) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_1056 : Slice 1056 1072 :=
  Slice.of_scan (lo := 1056) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_1072 : Slice 1072 1088 :=
  Slice.of_scan (lo := 1072) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_1088 : Slice 1088 1104 :=
  Slice.of_scan (lo := 1088) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_1104 : Slice 1104 1120 :=
  Slice.of_scan (lo := 1104) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_1120 : Slice 1120 1136 :=
  Slice.of_scan (lo := 1120) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_1136 : Slice 1136 1152 :=
  Slice.of_scan (lo := 1136) (n := 16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Reduce all the offers and direction tests in this block.
private theorem c_1152 : Slice 1152 1160 :=
  Slice.of_scan (lo := 1152) (n := 8) (by decide +kernel)

theorem all : Slice 0 1160 :=
  (Slice.join
    (Slice.join
      (Slice.join
        (Slice.join
          (Slice.join
            (Slice.join
              c_0
              c_16)
            (Slice.join
              c_32
              c_48))
          (Slice.join
            (Slice.join
              c_64
              c_80)
            (Slice.join
              c_96
              (Slice.join
                c_112
                c_128))))
        (Slice.join
          (Slice.join
            (Slice.join
              c_144
              c_160)
            (Slice.join
              c_176
              c_192))
          (Slice.join
            (Slice.join
              c_208
              c_224)
            (Slice.join
              c_240
              (Slice.join
                c_256
                c_272)))))
      (Slice.join
        (Slice.join
          (Slice.join
            (Slice.join
              c_288
              c_304)
            (Slice.join
              c_320
              c_336))
          (Slice.join
            (Slice.join
              c_352
              c_368)
            (Slice.join
              c_384
              (Slice.join
                c_400
                c_416))))
        (Slice.join
          (Slice.join
            (Slice.join
              c_432
              c_448)
            (Slice.join
              c_464
              c_480))
          (Slice.join
            (Slice.join
              c_496
              c_512)
            (Slice.join
              c_528
              (Slice.join
                c_544
                c_560))))))
    (Slice.join
      (Slice.join
        (Slice.join
          (Slice.join
            (Slice.join
              c_576
              c_592)
            (Slice.join
              c_608
              c_624))
          (Slice.join
            (Slice.join
              c_640
              c_656)
            (Slice.join
              c_672
              (Slice.join
                c_688
                c_704))))
        (Slice.join
          (Slice.join
            (Slice.join
              c_720
              c_736)
            (Slice.join
              c_752
              c_768))
          (Slice.join
            (Slice.join
              c_784
              c_800)
            (Slice.join
              c_816
              (Slice.join
                c_832
                c_848)))))
      (Slice.join
        (Slice.join
          (Slice.join
            (Slice.join
              c_864
              c_880)
            (Slice.join
              c_896
              c_912))
          (Slice.join
            (Slice.join
              c_928
              c_944)
            (Slice.join
              c_960
              (Slice.join
                c_976
                c_992))))
        (Slice.join
          (Slice.join
            (Slice.join
              c_1008
              c_1024)
            (Slice.join
              c_1040
              (Slice.join
                c_1056
                c_1072)))
          (Slice.join
            (Slice.join
              c_1088
              c_1104)
            (Slice.join
              c_1120
              (Slice.join
                c_1136
                c_1152)))))))

end CollatzLocal.Narrow.Gauss.OptimizedWindows

namespace CollatzLocal.Narrow.Gauss
open LiftReplay

theorem optimizedGeometry (i : ℕ) (hi : i < 1160) :
    Geometry (unpackProfile (bits Optimized.packedProfiles (72 * i) 72)) :=
  Cover.test_sound (OptimizedWindows.all i (Nat.zero_le _) hi)

theorem optimizedGeometry_data {B A D : ℕ} (i : ℕ) (hi : i < 1160) :
    Geometry ((unpackData 1160 Optimized.packedProfiles B A D).profile i) :=
  optimizedGeometry i hi

end CollatzLocal.Narrow.Gauss
end
