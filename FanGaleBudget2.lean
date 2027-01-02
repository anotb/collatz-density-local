module
public import FanGaleGroup
public import FanTideCold
public import FanTideGroup
import Mathlib.Tactic.NormNum

/-! Exact interval prices from Gale/emit.py. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
open Finset Scalar
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1000000
set_option maxRecDepth 20000

private theorem line2_0 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (9621/62500) (0) (592749/250000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (9621/62500) (0) (592749/250000000)
      (197/80) (4061/10000) (16490817/100000000) (1) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line2_1 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (1447122817/9621000000) (641/153936) (316739/1000000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (1447122817/9621000000) (641/153936) (316739/1000000000)
      (98801/50000) (3653/10000) (1668071/12500000) (52123117/100000000) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line2_2 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (5810556949/38644250000) (771/154577) (1312099/10000000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (5810556949/38644250000) (771/154577) (1312099/10000000000)
      (91721/50000) (3103/10000) (9629801/100000000) (16202481/50000000) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line2_3 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (5853128237/38837000000) (853/155348) (483929/10000000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (5853128237/38837000000) (853/155348) (483929/10000000000)
      (176101/100000) (2517/10000) (1267423/20000000) (9825667/50000000) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line2_4 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (2364861509/15620100000) (889/156201) (5887/400000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (2364861509/15620100000) (889/156201) (5887/400000000)
      (10959/6250) (483/2500) (93341/2500000) (11478501/100000000) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line2_5 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (299130623/1963625000) (443/78545) (3577/1000000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (299130623/1963625000) (443/78545) (3577/1000000000)
      (180207/100000) (703/5000) (123509/6250000) (1604281/25000000) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line2_6 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (605827949/3949400000) (859/157976) (829/1000000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (605827949/3949400000) (859/157976) (829/1000000000)
      (94367/50000) (3/25) (846349/100000000) (911487/25000000) = true by decide +kernel)
  push_cast at h
  exact h

theorem budget2 [Pack.HighBounds] : Budget 8269 13107 (31767/200000) (46430503041104551874419132944096154423919561/7725664525370625360367932000000000000000000) := by
  intro A ha hx inj
  have hu (x) (h : x ∈ A) := mask146_unit (hx x h)
  have ht : 3^8269 ≤ 2^13107 := by decide +kernel
  have hc := cold2 (t:=13107) (by decide) ha (code 8269 13107) hx
  have hn : (0:ℝ) ≤ ∑ i ∈ Ico (13107-72) 13107, Forecast.bits A (code 8269 13107) i :=
    sum_nonneg fun i _ => Forecast.bits_nonneg _ _ _
  have init := hc.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (by norm_num : (14837/100000:ℝ) ≤ (9621/62500)) hn) _)
  have a0 := group_plain (l:=8269) (t:=13107) 73 1065 (9621/62500) (592749/250000000) (5139982133/2500000000)
    ha hu Pack.warm line2_0 (by decide) (by decide) (by decide) init
  rw [show (5139982133/2500000000) + ((1065-73+1:ℕ):ℝ)*(592749/250000000) = (11025979703/2500000000:ℝ) by norm_num] at a0
  have a1 := group (t:=13107) 1066 1305 628 (1447122817/9621000000) (641/153936) (9621/62500) (316739/1000000000) (242/10000) (11025979703/2500000000)
    ha hx Pack.warm line2_1 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 1305 628 242 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1065 700 100 (by decide +kernel)) (by norm_num) a0
  rw [show (1447122817/9621000000)+(641/153936) = (154577/1000000:ℝ) by norm_num,
      show (1+(641/153936))*(11025979703/2500000000)+((1305-1066+1:ℕ):ℝ)*(316739/1000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(242/10000))+(641/153936)*33 =
            (11242074995842150012369/2405250000000000000000:ℝ) by norm_num] at a1
  have a2 := group (t:=13107) 1306 1759 779 (5810556949/38644250000) (771/154577) (154577/1000000) (1312099/10000000000) (244/10000) (11242074995842150012369/2405250000000000000000)
    ha hx Pack.warm line2_2 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 1759 779 244 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1305 851 100 (by decide +kernel)) (by norm_num) a1
  rw [show (5810556949/38644250000)+(771/154577) = (38837/250000:ℝ) by norm_num,
      show (1+(771/154577))*(11242074995842150012369/2405250000000000000000)+((1759-1306+1:ℕ):ℝ)*(1312099/10000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(244/10000))+(771/154577)*33 =
            (920846737245251188602369439/185898164625000000000000000:ℝ) by norm_num] at a2
  have a3 := group (t:=13107) 1760 2617 1066 (5853128237/38837000000) (853/155348) (38837/250000) (483929/10000000000) (238/10000) (920846737245251188602369439/185898164625000000000000000)
    ha hx Pack.warm line2_3 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 2617 1066 238 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1759 1138 100 (by decide +kernel)) (by norm_num) a2
  rw [show (5853128237/38837000000)+(853/155348) = (156201/1000000:ℝ) by norm_num,
      show (1+(853/155348))*(920846737245251188602369439/185898164625000000000000000)+((2617-1760+1:ℕ):ℝ)*(483929/10000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(238/10000))+(853/155348)*33 =
            (50390618318849650939899911196719/9626302692721500000000000000000:ℝ) by norm_num] at a3
  have a4 := group (t:=13107) 2618 4240 1607 (2364861509/15620100000) (889/156201) (156201/1000000) (5887/400000000) (239/10000) (50390618318849650939899911196719/9626302692721500000000000000000)
    ha hx Pack.warm line2_4 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 4240 1607 239 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 2617 1679 100 (by decide +kernel)) (by norm_num) a3
  rw [show (2364861509/15620100000)+(889/156201) = (15709/100000:ℝ) by norm_num,
      show (1+(889/156201))*(50390618318849650939899911196719/9626302692721500000000000000000)+((4240-2618+1:ℕ):ℝ)*(5887/400000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(239/10000))+(889/156201)*33 =
            (8281386291364611985247655242749976903/1503638106905791021500000000000000000:ℝ) by norm_num] at a4
  have a5 := group (t:=13107) 4241 7308 2631 (299130623/1963625000) (443/78545) (15709/100000) (3577/1000000000) (231/10000) (8281386291364611985247655242749976903/1503638106905791021500000000000000000)
    ha hx Pack.warm line2_5 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 7308 2631 231 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 4240 2703 100 (by decide +kernel)) (by norm_num) a4
  rw [show (299130623/1963625000)+(443/78545) = (19747/125000:ℝ) by norm_num,
      show (1+(443/78545))*(8281386291364611985247655242749976903/1503638106905791021500000000000000000)+((7308-4241+1:ℕ):ℝ)*(3577/1000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(231/10000))+(443/78545)*33 =
            (29608312652642740165205361478361668221523/5134924135083276338422500000000000000000:ℝ) by norm_num] at a5
  have a6 := group (t:=13107) 7309 13107 4567 (605827949/3949400000) (859/157976) (19747/125000) (829/1000000000) (215/10000) (29608312652642740165205361478361668221523/5134924135083276338422500000000000000000)
    ha hx Pack.warm line2_6 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 13107 4567 215 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 7308 4639 100 (by decide +kernel)) (by norm_num) a5
  rw [show (605827949/3949400000)+(859/157976) = (31767/200000:ℝ) by norm_num,
      show (1+(859/157976))*(29608312652642740165205361478361668221523/5134924135083276338422500000000000000000)+((13107-7309+1:ℕ):ℝ)*(829/1000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(215/10000))+(859/157976)*33 =
            (46430503041104551874419132944096154423919561/7725664525370625360367932000000000000000000:ℝ) by norm_num] at a6
  have eq (n : ℕ) : Ico 0 n = range n := by ext x; simp
  rw [Nat.sub_self,eq] at a6
  exact a6

#print axioms budget2
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end
