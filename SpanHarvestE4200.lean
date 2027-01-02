module
public import SpanHarvestRaw

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

theorem E4200CoreAt5815 : Lite.pack row 5815 8 = true := by decide +kernel
theorem E4200CoreAt5823 : Lite.pack row 5823 8 = true := by decide +kernel
theorem E4200CoreAt5831 : Lite.pack row 5831 8 = true := by decide +kernel
theorem E4200CoreAt5839 : Lite.pack row 5839 8 = true := by decide +kernel
theorem E4200CoreAt5847 : Lite.pack row 5847 8 = true := by decide +kernel
theorem E4200CoreAt5855 : Lite.pack row 5855 8 = true := by decide +kernel
theorem E4200CoreAt5863 : Lite.pack row 5863 8 = true := by decide +kernel
theorem E4200CoreAt5871 : Lite.pack row 5871 8 = true := by decide +kernel
theorem E4200CoreAt5879 : Lite.pack row 5879 8 = true := by decide +kernel
theorem E4200CoreAt5887 : Lite.pack row 5887 8 = true := by decide +kernel
theorem E4200CoreAt5895 : Lite.pack row 5895 8 = true := by decide +kernel
theorem E4200CoreAt5903 : Lite.pack row 5903 8 = true := by decide +kernel
theorem E4200CoreAt5911 : Lite.pack row 5911 8 = true := by decide +kernel
theorem E4200CoreAt5919 : Lite.pack row 5919 8 = true := by decide +kernel
theorem E4200CoreAt5927 : Lite.pack row 5927 8 = true := by decide +kernel
theorem E4200CoreAt5935 : Lite.pack row 5935 8 = true := by decide +kernel
theorem E4200CoreAt5943 : Lite.pack row 5943 8 = true := by decide +kernel
theorem E4200CoreAt5951 : Lite.pack row 5951 8 = true := by decide +kernel
theorem E4200CoreAt5959 : Lite.pack row 5959 8 = true := by decide +kernel
theorem E4200CoreAt5967 : Lite.pack row 5967 8 = true := by decide +kernel
theorem E4200CoreAt5975 : Lite.pack row 5975 8 = true := by decide +kernel
theorem E4200CoreAt5983 : Lite.pack row 5983 8 = true := by decide +kernel
theorem E4200CoreAt5991 : Lite.pack row 5991 8 = true := by decide +kernel
theorem E4200CoreAt5999 : Lite.pack row 5999 8 = true := by decide +kernel
theorem E4200CoreAt6007 : Lite.pack row 6007 8 = true := by decide +kernel
theorem E4200CoreAt6015 : Lite.pack row 6015 8 = true := by decide +kernel
theorem E4200CoreAt6023 : Lite.pack row 6023 8 = true := by decide +kernel
theorem E4200CoreAt6031 : Lite.pack row 6031 8 = true := by decide +kernel
theorem E4200CoreAt6039 : Lite.pack row 6039 8 = true := by decide +kernel
theorem E4200CoreAt6047 : Lite.pack row 6047 8 = true := by decide +kernel
theorem E4200CoreAt6055 : Lite.pack row 6055 8 = true := by decide +kernel
theorem E4200CoreAt6063 : Lite.pack row 6063 8 = true := by decide +kernel
theorem E4200CoreAt6071 : Lite.pack row 6071 8 = true := by decide +kernel
theorem E4200CoreAt6079 : Lite.pack row 6079 8 = true := by decide +kernel
theorem E4200CoreAt6087 : Lite.pack row 6087 8 = true := by decide +kernel
theorem E4200CoreAt6095 : Lite.pack row 6095 8 = true := by decide +kernel
theorem E4200CoreAt6103 : Lite.pack row 6103 8 = true := by decide +kernel
theorem E4200CoreAt6111 : Lite.pack row 6111 8 = true := by decide +kernel
theorem E4200CoreAt6119 : Lite.pack row 6119 8 = true := by decide +kernel
theorem E4200CoreAt6127 : Lite.pack row 6127 8 = true := by decide +kernel
theorem E4200CoreAt6135 : Lite.pack row 6135 8 = true := by decide +kernel
theorem E4200CoreAt6143 : Lite.pack row 6143 8 = true := by decide +kernel
theorem E4200CoreAt6151 : Lite.pack row 6151 8 = true := by decide +kernel
theorem E4200CoreAt6159 : Lite.pack row 6159 8 = true := by decide +kernel
theorem E4200CoreAt6167 : Lite.pack row 6167 8 = true := by decide +kernel
theorem E4200CoreAt6175 : Lite.pack row 6175 8 = true := by decide +kernel
theorem E4200CoreAt6183 : Lite.pack row 6183 8 = true := by decide +kernel
theorem E4200CoreAt6191 : Lite.pack row 6191 8 = true := by decide +kernel
theorem E4200CoreAt6199 : Lite.pack row 6199 8 = true := by decide +kernel
theorem E4200CoreAt6207 : Lite.pack row 6207 8 = true := by decide +kernel
theorem E4200CoreAt6215 : Lite.pack row 6215 8 = true := by decide +kernel
theorem E4200CoreAt6223 : Lite.pack row 6223 8 = true := by decide +kernel
theorem E4200CoreAt6231 : Lite.pack row 6231 4 = true := by decide +kernel

theorem E4200Core : Lite.pack row 5815 420 = true :=
  (Ladder.pair (f:=row) (a:=5815) (b:=6023) (n:=208) (m:=212) rfl (Ladder.pair (f:=row) (a:=5815) (b:=5919) (n:=104) (m:=104) rfl (Ladder.pair (f:=row) (a:=5815) (b:=5863) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=5815) (b:=5839) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=5815) (b:=5823) (n:=8) (m:=16) rfl E4200CoreAt5815 (Ladder.pair (f:=row) (a:=5823) (b:=5831) (n:=8) (m:=8) rfl E4200CoreAt5823 E4200CoreAt5831)) (Ladder.pair (f:=row) (a:=5839) (b:=5847) (n:=8) (m:=16) rfl E4200CoreAt5839 (Ladder.pair (f:=row) (a:=5847) (b:=5855) (n:=8) (m:=8) rfl E4200CoreAt5847 E4200CoreAt5855))) (Ladder.pair (f:=row) (a:=5863) (b:=5887) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5863) (b:=5871) (n:=8) (m:=16) rfl E4200CoreAt5863 (Ladder.pair (f:=row) (a:=5871) (b:=5879) (n:=8) (m:=8) rfl E4200CoreAt5871 E4200CoreAt5879)) (Ladder.pair (f:=row) (a:=5887) (b:=5903) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5887) (b:=5895) (n:=8) (m:=8) rfl E4200CoreAt5887 E4200CoreAt5895) (Ladder.pair (f:=row) (a:=5903) (b:=5911) (n:=8) (m:=8) rfl E4200CoreAt5903 E4200CoreAt5911)))) (Ladder.pair (f:=row) (a:=5919) (b:=5967) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=5919) (b:=5943) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=5919) (b:=5927) (n:=8) (m:=16) rfl E4200CoreAt5919 (Ladder.pair (f:=row) (a:=5927) (b:=5935) (n:=8) (m:=8) rfl E4200CoreAt5927 E4200CoreAt5935)) (Ladder.pair (f:=row) (a:=5943) (b:=5951) (n:=8) (m:=16) rfl E4200CoreAt5943 (Ladder.pair (f:=row) (a:=5951) (b:=5959) (n:=8) (m:=8) rfl E4200CoreAt5951 E4200CoreAt5959))) (Ladder.pair (f:=row) (a:=5967) (b:=5991) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=5967) (b:=5975) (n:=8) (m:=16) rfl E4200CoreAt5967 (Ladder.pair (f:=row) (a:=5975) (b:=5983) (n:=8) (m:=8) rfl E4200CoreAt5975 E4200CoreAt5983)) (Ladder.pair (f:=row) (a:=5991) (b:=6007) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=5991) (b:=5999) (n:=8) (m:=8) rfl E4200CoreAt5991 E4200CoreAt5999) (Ladder.pair (f:=row) (a:=6007) (b:=6015) (n:=8) (m:=8) rfl E4200CoreAt6007 E4200CoreAt6015))))) (Ladder.pair (f:=row) (a:=6023) (b:=6127) (n:=104) (m:=108) rfl (Ladder.pair (f:=row) (a:=6023) (b:=6071) (n:=48) (m:=56) rfl (Ladder.pair (f:=row) (a:=6023) (b:=6047) (n:=24) (m:=24) rfl (Ladder.pair (f:=row) (a:=6023) (b:=6031) (n:=8) (m:=16) rfl E4200CoreAt6023 (Ladder.pair (f:=row) (a:=6031) (b:=6039) (n:=8) (m:=8) rfl E4200CoreAt6031 E4200CoreAt6039)) (Ladder.pair (f:=row) (a:=6047) (b:=6055) (n:=8) (m:=16) rfl E4200CoreAt6047 (Ladder.pair (f:=row) (a:=6055) (b:=6063) (n:=8) (m:=8) rfl E4200CoreAt6055 E4200CoreAt6063))) (Ladder.pair (f:=row) (a:=6071) (b:=6095) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6071) (b:=6079) (n:=8) (m:=16) rfl E4200CoreAt6071 (Ladder.pair (f:=row) (a:=6079) (b:=6087) (n:=8) (m:=8) rfl E4200CoreAt6079 E4200CoreAt6087)) (Ladder.pair (f:=row) (a:=6095) (b:=6111) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6095) (b:=6103) (n:=8) (m:=8) rfl E4200CoreAt6095 E4200CoreAt6103) (Ladder.pair (f:=row) (a:=6111) (b:=6119) (n:=8) (m:=8) rfl E4200CoreAt6111 E4200CoreAt6119)))) (Ladder.pair (f:=row) (a:=6127) (b:=6183) (n:=56) (m:=52) rfl (Ladder.pair (f:=row) (a:=6127) (b:=6151) (n:=24) (m:=32) rfl (Ladder.pair (f:=row) (a:=6127) (b:=6135) (n:=8) (m:=16) rfl E4200CoreAt6127 (Ladder.pair (f:=row) (a:=6135) (b:=6143) (n:=8) (m:=8) rfl E4200CoreAt6135 E4200CoreAt6143)) (Ladder.pair (f:=row) (a:=6151) (b:=6167) (n:=16) (m:=16) rfl (Ladder.pair (f:=row) (a:=6151) (b:=6159) (n:=8) (m:=8) rfl E4200CoreAt6151 E4200CoreAt6159) (Ladder.pair (f:=row) (a:=6167) (b:=6175) (n:=8) (m:=8) rfl E4200CoreAt6167 E4200CoreAt6175))) (Ladder.pair (f:=row) (a:=6183) (b:=6207) (n:=24) (m:=28) rfl (Ladder.pair (f:=row) (a:=6183) (b:=6191) (n:=8) (m:=16) rfl E4200CoreAt6183 (Ladder.pair (f:=row) (a:=6191) (b:=6199) (n:=8) (m:=8) rfl E4200CoreAt6191 E4200CoreAt6199)) (Ladder.pair (f:=row) (a:=6207) (b:=6223) (n:=16) (m:=12) rfl (Ladder.pair (f:=row) (a:=6207) (b:=6215) (n:=8) (m:=8) rfl E4200CoreAt6207 E4200CoreAt6215) (Ladder.pair (f:=row) (a:=6223) (b:=6231) (n:=8) (m:=4) rfl E4200CoreAt6223 E4200CoreAt6231))))))

#print axioms E4200Core
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
end
