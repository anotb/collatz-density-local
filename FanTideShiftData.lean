module
public import FanTideMask
public import FanPlane
public import FanPlaneFastRead

/-! The two kinds of marked successor are distinguished before the packed check.
The envelope per residue also checks which kind each successor belongs to. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Scale
open Batch PredictJet Frugal

set_option maxHeartbeats 160000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 150000

def broad (r : ℕ) : Bool :=
  r%243 == 91 || r%243 == 76 || r%243 == 175 || r%243 == 202 || r%243 == 121 ||
  r%243 == 182 || r%243 == 152 || r%243 == 107 || r%243 == 161 || r%243 == 242

def proposed : ℕ → ℕ := fastPlane% "../Pulse/Shift/scale.bin"

def up (n d : ℕ) := (n+d-1)/d
def factor (r : ℕ) := if broad r then 10140 else 10000

def table (x : ℕ) : Plane.Coeff :=
  let w := 10000 * maskWN x
  ⟨up (5900*300000000*300000000*maskB x) w,
    up (8409*300000000*maskA x) w,
    up (factor ((2*x-1)/3)*300000000*maskB x) w, 0, 300000000⟩

def P (x : ℕ) := Plane.value .d12 proposed x

theorem checked : Plane.check .d12 proposed table 0 1725000000 = true := by
  decide +kernel

def peakWord : ℕ := 0x65e8e4e715899c5b00000000199ccc1438e820c00000000041953c6d1e755b4b0000000043ac72911ed46c4c000000001a421877271ac3b9000000002438a1e62c5173250000000025fbbe0b1645f9d40000000024a9af841e45b5a2000000002b88dbc01f39ee06000000002e80d2581501ece9000000001e1a1c182e8ff44d0000000034b40836235311150000000042680cfe33632a66000000001a7ccd284ccd7613000000002412ae822b9979fd0000000023fff86b15992ad400000000207604082579291e00000000252265cc384ea71d0000000044b013c31f7190130000000018fb709e2dfb69cd00000000566bfaf223cc1f1800000000375f3be91f56834d000000001ec8ac134af52694000000002a02088f2ca779f400000000261642e627d0c921000000003d1c265d25d6bc0e0000000034b3b3851f7fbe2d000000005b55732c19110a640000000016cbd4d82e910cae0000000033d9402e2372fd0b0000000056d5053826ff11320000000019af4c0b212b196b00000000203d0aa3269a49a8000000002c9034cb1f5650f1000000001fdb4b521afa5ba90000000042f5ef402440cddb00000000399d8f0d15362bad0000000025648e7926777096000000002b6331e61db578600000000036ae96b8274e312d000000001e83261355b226ae000000002a91fdf23726118f000000001f02cfd616149c3400000000254463841ff0b1e9000000002452cb82249bb621000000005923c6fa19501154000000001db4509837d757ba00000000351a55c81e55719f000000002dc0cdf31b4be46a000000002f59481339c273550000000023ac4e2048ac0e15000000002cff7c0d19e2db7300000000258cba7f2006fea80000000025756b652c512bed000000003b21dfc8132b59c4000000001dcf28654904621d000000002d0d3ab61b1bfb8f00000000376089571ac9c973000000001e7c3a6b3072e76c000000002a27feac247c0a4b000000002595ef7619a8651d000000002e5fe2461a13bf3500000000342fd93d1e8b5b50000000002771a1f418fa77e5000000001981f63426794c1c000000002de809691dff5afd000000002dcd14501f9357e900000000254427a131b970390000000034e1861a25e24ae50000000020150e1b19a29354000000001eae0a311f9b15e2000000002b1cc0512be24bf40000000039d8980615730b7a00000000193991ea26839e8600000000421a4e5a2c77b42c000000002dbe987519cc764b0000000024e6eb8b30a48bec00000000235470d43795f799000000003948fcf61f07ea45000000002ebdfaba302bc9dd000000002b2689cc244908b700000000
def peak (x : ℕ) := (peakWord >>> (32*(x%243)))%4294967296

private theorem caps : ∀ i : Fin 729,
    peak i < 2147483648 ∧
    peak i ≤ (if broad i then 1725000000 else 1200000000) ∧
    Plane.allLe (Plane.row proposed i) (peak i * repeatOnes 729) = true := by
  decide +kernel

theorem peak_at (x : ℕ) : P x ≤ peak x ∧
    peak x ≤ (if broad x then 1725000000 else 1200000000) := by
  let r := x%729
  obtain ⟨hp,hc,hq⟩ := caps ⟨r,Nat.mod_lt _ (by decide)⟩
  change Plane.allLe (Plane.row proposed r) (peak r * repeatOnes 729) = true at hq
  rw [Plane.row_eq,copies] at hq
  have ht := Plane.allLe_spec (fun j _ => (Plane.cell_lt proposed r j).trans
    (by decide)) (fun _ _ => hp.trans (by decide)) hq
  have hm : P x ≤ peak r := ht (x/729%729) (Nat.mod_lt _ (by decide))
  change peak r ≤ (if broad r then 1725000000 else 1200000000) at hc
  have hmod : r%243=x%243 := Nat.mod_mod_of_dvd x (by decide : 243 ∣ 729)
  unfold peak broad at hc
  unfold peak at hm
  unfold peak broad
  rw [hmod] at hc hm
  exact ⟨hm,hc⟩

theorem peak146 (x : ℕ) (hx : x%243=146) : P x ≤ 540871331 := by
  apply (peak_at x).1.trans
  unfold peak
  rw [hx]
  decide +kernel

#print axioms checked
#print axioms peak_at
#print axioms peak146
end CollatzLocal.TritCube.Path.Fan.Tide.Scale
end
