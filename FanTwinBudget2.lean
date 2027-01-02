module
public import FanTwinGroup
public import FanGaleGroup
public import FanTideCold
public import FanTideGroup
import all FanGaleBudget2
import Mathlib.Tactic.NormNum

/-! Signed correction on the 13107 dates. Only unmodified prefixes occur in the
information price for the already revealed ternary observations. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 1000000
set_option maxRecDepth 20000

private theorem row2_0 : Cubic (347621/2500000) (48643/10000000) (41921/10000000000) := by
  have hh := Bound.certified (show Bound.check (622059967/9728600000) (189660991/60000000000) (9379/600000) (347621/2500000) (41921/10000000000) (239211/400000) (219779/6250000000) (784017/20000000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row2_1 : Cubic (41912629883/312500000000) (29123/5000000) (1647289/5000000000) := by
  have hh := Bound.certified (show Bound.check (361777037/5824600000) (189660991/60000000000) (9379/600000) (41912629883/312500000000) (1647289/5000000000) (6515613/10000000) (232814941/100000000000) (2382124833/1000000000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row2_2 : Cubic (1347479468177/10000000000000) (61473/10000000) (553/10000000000) := by
  have hh := Bound.certified (show Bound.check (757660237/12294600000) (189660991/60000000000) (9379/600000) (1347479468177/10000000000000) (553/10000000000) (6088539/10000000) (448531/1000000000000) (6147/12500000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row2_3 : Cubic (1354018836053/10000000000000) (65037/10000000) (0) := by
  have hh := Bound.certified (show Bound.check (795328153/13007400000) (189660991/60000000000) (9379/600000) (1354018836053/10000000000000) (0) (3035343/5000000) (0) (3533/500000000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row2_4 : Cubic (1374582565959/10000000000000) (26353/5000000) (1371/500000000) := by
  have hh := Bound.certified (show Bound.check (332500907/5270600000) (189660991/60000000000) (9379/600000) (1374582565959/10000000000000) (1371/500000000) (6020013/10000000) (22698261/1000000000000) (785521/31250000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row2_5 : Cubic (1384626362129/10000000000000) (50613/10000000) (0) := by
  have hh := Bound.certified (show Bound.check (642880897/10122600000) (189660991/60000000000) (9379/600000) (1384626362129/10000000000000) (0) (1497103/2500000) (0) (8251/1000000000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row2_6 : Cubic (1395137969129/10000000000000) (381/80000) (0) := by
  have hh := Bound.certified (show Bound.check (24452029/381000000) (189660991/60000000000) (9379/600000) (1395137969129/10000000000000) (0) (2980241/5000000) (0) (6701/1000000000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

theorem budget2 [Pack.HighBounds] (hv : Valid) : Budget 8269 13107 (1442762969129/10000000000000) (190322339/30000000) := by
  intro A ha hx _inj
  have hu (x) (h : x ∈ A) := mask146_unit (hx x h)
  have ht : 3^8269 ≤ 2^13107 := by decide +kernel
  have hc := cold2 (t:=13107) (by decide) ha (code 8269 13107) hx
  have hn : (0:ℝ) ≤ ∑ i ∈ Ico (13107-72) 13107, Forecast.bits A (code 8269 13107) i :=
    sum_nonneg fun i _ => Forecast.bits_nonneg _ _ _
  have init := hc.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (by norm_num : (14837/100000:ℝ) ≤ (9621/62500)) hn) _)
  have a0 := group_plain (l:=8269) (t:=13107) 73 1065 (9621/62500) (592749/250000000) (5139982133/2500000000)
    ha hu Pack.warm Gale.line2_0 (by decide) (by decide) (by decide) init
  rw [show (5139982133/2500000000) + ((1065-73+1:ℕ):ℝ)*(592749/250000000) = (11025979703/2500000000:ℝ) by norm_num] at a0
  have a1 := Gale.group (t:=13107) 1066 1305 628 (1447122817/9621000000) (641/153936) (9621/62500) (316739/1000000000) (242/10000) (11025979703/2500000000)
    ha hx Pack.warm Gale.line2_1 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 1305 628 242 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1065 700 100 (by decide +kernel)) (by norm_num) a0
  rw [show (1447122817/9621000000)+(641/153936) = (154577/1000000:ℝ) by norm_num,
      show (1+(641/153936))*(11025979703/2500000000)+((1305-1066+1:ℕ):ℝ)*(316739/1000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(242/10000))+(641/153936)*33 =
            (11242074995842150012369/2405250000000000000000:ℝ) by norm_num] at a1
  have a2 := Gale.group (t:=13107) 1306 1759 779 (5810556949/38644250000) (771/154577) (154577/1000000) (1312099/10000000000) (244/10000) (11242074995842150012369/2405250000000000000000)
    ha hx Pack.warm Gale.line2_2 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 1759 779 244 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1305 851 100 (by decide +kernel)) (by norm_num) a1
  rw [show (5810556949/38644250000)+(771/154577) = (38837/250000:ℝ) by norm_num,
      show (1+(771/154577))*(11242074995842150012369/2405250000000000000000)+((1759-1306+1:ℕ):ℝ)*(1312099/10000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(244/10000))+(771/154577)*33 =
            (920846737245251188602369439/185898164625000000000000000:ℝ) by norm_num] at a2
  have a3 := Gale.group (t:=13107) 1760 2617 1066 (5853128237/38837000000) (853/155348) (38837/250000) (483929/10000000000) (238/10000) (920846737245251188602369439/185898164625000000000000000)
    ha hx Pack.warm Gale.line2_3 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 2617 1066 238 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1759 1138 100 (by decide +kernel)) (by norm_num) a2
  rw [show (5853128237/38837000000)+(853/155348) = (156201/1000000:ℝ) by norm_num,
      show (1+(853/155348))*(920846737245251188602369439/185898164625000000000000000)+((2617-1760+1:ℕ):ℝ)*(483929/10000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(238/10000))+(853/155348)*33 =
            (50390618318849650939899911196719/9626302692721500000000000000000:ℝ) by norm_num] at a3
  have a4 := Gale.group (t:=13107) 2618 4240 1607 (2364861509/15620100000) (889/156201) (156201/1000000) (5887/400000000) (239/10000) (50390618318849650939899911196719/9626302692721500000000000000000)
    ha hx Pack.warm Gale.line2_4 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 4240 1607 239 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 2617 1679 100 (by decide +kernel)) (by norm_num) a3
  rw [show (2364861509/15620100000)+(889/156201) = (15709/100000:ℝ) by norm_num,
      show (1+(889/156201))*(50390618318849650939899911196719/9626302692721500000000000000000)+((4240-2618+1:ℕ):ℝ)*(5887/400000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(239/10000))+(889/156201)*33 =
            (8281386291364611985247655242749976903/1503638106905791021500000000000000000:ℝ) by norm_num] at a4
  have a5 := Gale.group (t:=13107) 4241 7308 2631 (299130623/1963625000) (443/78545) (15709/100000) (3577/1000000000) (231/10000) (8281386291364611985247655242749976903/1503638106905791021500000000000000000)
    ha hx Pack.warm Gale.line2_5 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 7308 2631 231 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 4240 2703 100 (by decide +kernel)) (by norm_num) a4
  rw [show (299130623/1963625000)+(443/78545) = (19747/125000:ℝ) by norm_num,
      show (1+(443/78545))*(8281386291364611985247655242749976903/1503638106905791021500000000000000000)+((7308-4241+1:ℕ):ℝ)*(3577/1000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(231/10000))+(443/78545)*33 =
            (29608312652642740165205361478361668221523/5134924135083276338422500000000000000000:ℝ) by norm_num] at a5
  have c0 := initial (t:=13107) ha (code 8269 13107) hx (by decide) (347621/2500000) (1441998689/625000000) (by norm_num)
  have t0 := plain (t:=13107) 1065 (347621/2500000) (48643/10000000) (41921/10000000000) (1441998689/625000000) (94578439/20000000)
    ha (code 8269 13107) hu Pack.warm hv row2_0 (by norm_num) (by decide) (by decide) (by norm_num) c0
  have t1 := group (t:=13107) 1066 1305 628 (41912629883/312500000000) (29123/5000000) (1647289/5000000000) (242/10000)
      (9621/62500) (11025979703/2500000000) (347621/2500000) (94578439/20000000) (43732817383/312500000000) (252664957/50000000)
    ha hx Pack.warm hv row2_1 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 1305 628 242 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1065 700 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a0 t0
  have t2 := group (t:=13107) 1306 1759 779 (1347479468177/10000000000000) (61473/10000000) (553/10000000000) (244/10000)
      (154577/1000000) (11242074995842150012369/2405250000000000000000) (43732817383/312500000000) (252664957/50000000) (1408952468177/10000000000000) (531255071/100000000)
    ha hx Pack.warm hv row2_2 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 1759 779 244 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1305 851 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a1 t1
  have t3 := group (t:=13107) 1760 2617 1066 (1354018836053/10000000000000) (65037/10000000) (0) (238/10000)
      (38837/250000) (920846737245251188602369439/185898164625000000000000000) (1408952468177/10000000000000) (531255071/100000000) (1419055836053/10000000000000) (69829283/12500000)
    ha hx Pack.warm hv row2_3 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 2617 1066 238 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1759 1138 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a2 t2
  have t4 := group (t:=13107) 2618 4240 1607 (1374582565959/10000000000000) (26353/5000000) (1371/500000000) (239/10000)
      (156201/1000000) (50390618318849650939899911196719/9626302692721500000000000000000) (1419055836053/10000000000000) (69829283/12500000) (1427288565959/10000000000000) (581937961/100000000)
    ha hx Pack.warm hv row2_4 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 4240 1607 239 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 2617 1679 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a3 t3
  have t5 := group (t:=13107) 4241 7308 2631 (1384626362129/10000000000000) (50613/10000000) (0) (231/10000)
      (15709/100000) (8281386291364611985247655242749976903/1503638106905791021500000000000000000) (1427288565959/10000000000000) (581937961/100000000) (1435239362129/10000000000000) (302021947/50000000)
    ha hx Pack.warm hv row2_5 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 7308 2631 231 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 4240 2703 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a4 t4
  have t6 := group (t:=13107) 7309 13106 4567 (1395137969129/10000000000000) (381/80000) (0) (215/10000)
      (19747/125000) (29608312652642740165205361478361668221523/5134924135083276338422500000000000000000) (1435239362129/10000000000000) (302021947/50000000) (1442762969129/10000000000000) (62494113/10000000)
    ha hx Pack.warm hv row2_6 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 13106 4567 215 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 7308 4639 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a5 t5
  exact finish ha (code 8269 13107) hu Pack.warm (by decide) (by norm_num) (by norm_num) t6

#print axioms budget2
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
