module
public import FanTwinGroup
public import FanGaleGroup
public import FanTideCold
public import FanTideGroup
import all FanGaleBudget1
import Mathlib.Tactic.NormNum

/-! Signed correction on the 28142 dates. Only unmodified prefixes occur in the
information price for the already revealed ternary observations. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 1000000
set_option maxRecDepth 20000

private theorem row1_0 : Cubic (1340413/10000000) (12811/2000000) (47773/5000000000) := by
  have hh := Bound.certified (show Bound.check (156989879/2562200000) (189660991/60000000000) (9379/600000) (1340413/10000000) (47773/5000000000) (6123299/10000000) (76450511/1000000000000) (1300567/15625000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row1_1 : Cubic (319332231139/2500000000000) (36933/5000000) (5287089/5000000000) := by
  have hh := Bound.certified (show Bound.check (444320927/7386600000) (189660991/60000000000) (9379/600000) (319332231139/2500000000000) (5287089/5000000000) (1787667/2500000) (62040417/10000000000) (1446028607/250000000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row1_2 : Cubic (257063846811/2000000000000) (77201/10000000) (3412019/5000000000) := by
  have hh := Bound.certified (show Bound.check (923889469/15440200000) (189660991/60000000000) (9379/600000) (257063846811/2000000000000) (3412019/5000000000) (1383247/2000000) (1069949433/250000000000) (4125364009/1000000000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row1_3 : Cubic (6472728379/50000000000) (15949/2000000) (3472707/10000000000) := by
  have hh := Bound.certified (show Bound.check (190155401/3189800000) (189660991/60000000000) (9379/600000) (6472728379/50000000000) (3472707/10000000000) (6637299/10000000) (2364866843/1000000000000) (475066159/200000000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row1_4 : Cubic (16267033303/125000000000) (4283/500000) (179/5000000000) := by
  have hh := Bound.certified (show Bound.check (6333079/107075000) (189660991/60000000000) (9379/600000) (16267033303/125000000000) (179/5000000000) (3107803/5000000) (69927/250000000000) (300973/1000000000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row1_5 : Cubic (33186590811/250000000000) (1401/200000) (1/78125000) := by
  have hh := Bound.certified (show Bound.check (16966211/280200000) (189660991/60000000000) (9379/600000) (33186590811/250000000000) (1/78125000) (1535809/2500000) (50851/500000000000) (55351/500000000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row1_6 : Cubic (1344278163503/10000000000000) (62701/10000000) (1/400000000) := by
  have hh := Bound.certified (show Bound.check (770638969/12540200000) (189660991/60000000000) (9379/600000) (1344278163503/10000000000000) (1/400000000) (609717/1000000) (1369/62500000000) (25309/1000000000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

private theorem row1_7 : Cubic (169741459921/1250000000000) (57853/10000000) (0) := by
  have hh := Bound.certified (show Bound.check (719400457/11570600000) (189660991/60000000000) (9379/600000) (169741459921/1250000000000) (0) (6060089/10000000) (0) (1523/250000000000) = true by decide +kernel)
  push_cast at hh
  unfold Cubic
  convert hh using 1
  norm_num

theorem budget1 [Pack.HighBounds] (hv : Valid) : Budget 17755 28142 (176973084921/1250000000000) (2718607571/300000000) := by
  intro A ha hx _inj
  have hu (x) (h : x ∈ A) := mask146_unit (hx x h)
  have ht : 3^17755 ≤ 2^28142 := by decide +kernel
  have hc := cold1 (t:=28142) (by decide) ha (code 17755 28142) hx
  have hn : (0:ℝ) ≤ ∑ i ∈ Ico (28142-72) 28142, Forecast.bits A (code 17755 28142) i :=
    sum_nonneg fun i _ => Forecast.bits_nonneg _ _ _
  have init := hc.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (by norm_num : (34293/250000:ℝ) ≤ (72983/500000)) hn) _)
  have a0 := group_plain (l:=17755) (t:=28142) 73 1039 (72983/500000) (16069381/5000000000) (2889773793/1250000000)
    ha hu Pack.warm Gale.line1_0 (by decide) (by decide) (by decide) init
  rw [show (2889773793/1250000000) + ((1039-73+1:ℕ):ℝ)*(16069381/5000000000) = (27098186599/5000000000:ℝ) by norm_num] at a0
  have a1 := Gale.group (t:=28142) 1040 1322 611 (10340033117/72983000000) (733/145966) (72983/500000) (4457459/5000000000) (453/10000) (27098186599/5000000000)
    ha hx Pack.warm Gale.line1_1 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 1322 611 453 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1039 683 100 (by decide +kernel)) (by norm_num) a0
  rw [show (10340033117/72983000000)+(733/145966) = (146699/1000000:ℝ) by norm_num,
      show (1+(733/145966))*(27098186599/5000000000)+((1322-1040+1:ℕ):ℝ)*(4457459/5000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(453/10000))+(733/145966)*33 =
            (216188794031083602950591/36491500000000000000000:ℝ) by norm_num] at a1
  have a2 := Gale.group (t:=28142) 1323 1857 790 (20750919099/146699000000) (902/146699) (146699/1000000) (5974983/10000000000) (445/10000) (216188794031083602950591/36491500000000000000000)
    ha hx Pack.warm Gale.line1_2 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 1857 790 445 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1322 862 100 (by decide +kernel)) (by norm_num) a1
  rw [show (20750919099/146699000000)+(902/146699) = (147601/1000000:ℝ) by norm_num,
      show (1+(902/146699))*(216188794031083602950591/36491500000000000000000)+((1857-1323+1:ℕ):ℝ)*(5974983/10000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(445/10000))+(902/146699)*33 =
            (8755001734840748485728259319/1338316639625000000000000000:ℝ) by norm_num] at a2
  have a3 := Gale.group (t:=28142) 1858 2868 1127 (10452763517/73800500000) (1033/147601) (147601/1000000) (4054481/10000000000) (446/10000) (8755001734840748485728259319/1338316639625000000000000000)
    ha hx Pack.warm Gale.line1_3 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 2868 1127 446 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1857 1199 100 (by decide +kernel)) (by norm_num) a2
  rw [show (10452763517/73800500000)+(1033/147601) = (74317/500000:ℝ) by norm_num,
      show (1+(1033/147601))*(8755001734840748485728259319/1338316639625000000000000000)+((2868-1858+1:ℕ):ℝ)*(4054481/10000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(446/10000))+(1033/147601)*33 =
            (2878912473160581613246263523180811/395073748650579250000000000000000:ℝ) by norm_num] at a3
  have a4 := Gale.group (t:=28142) 2869 4780 1765 (2641252797/18579250000) (565/74317) (74317/500000) (333273/1250000000) (439/10000) (2878912473160581613246263523180811/395073748650579250000000000000000)
    ha hx Pack.warm Gale.line1_4 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 4780 1765 439 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 2868 1837 100 (by decide +kernel)) (by norm_num) a3
  rw [show (2641252797/18579250000)+(565/74317) = (37441/250000:ℝ) by norm_num,
      show (1+(565/74317))*(2878912473160581613246263523180811/395073748650579250000000000000000)+((4780-2869+1:ℕ):ℝ)*(333273/1250000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(439/10000))+(565/74317)*33 =
            (479210251655827862561349916084795770743/58721391556930196244500000000000000000:ℝ) by norm_num] at a4
  have a5 := Gale.group (t:=28142) 4781 8395 2972 (5352455683/37441000000) (1199/149764) (37441/250000) (805881/5000000000) (418/10000) (479210251655827862561349916084795770743/58721391556930196244500000000000000000)
    ha hx Pack.warm Gale.line1_5 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 8395 2972 418 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 4780 3044 100 (by decide +kernel)) (by norm_num) a4
  rw [show (5352455683/37441000000)+(1199/149764) = (150963/1000000:ℝ) by norm_num,
      show (1+(1199/149764))*(479210251655827862561349916084795770743/58721391556930196244500000000000000000)+((8395-4781+1:ℕ):ℝ)*(805881/5000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(418/10000))+(1199/149764)*33 =
            (80273312923764575982575567969922137028562461/8794350485132093910361298000000000000000000:ℝ) by norm_num] at a5
  have a6 := Gale.group (t:=28142) 8396 15227 5252 (1449021561/10064200000) (414/50321) (150963/1000000) (831889/10000000000) (392/10000) (80273312923764575982575567969922137028562461/8794350485132093910361298000000000000000000)
    ha hx Pack.warm Gale.line1_6 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 15227 5252 392 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 8395 5324 100 (by decide +kernel)) (by norm_num) a5
  rw [show (1449021561/10064200000)+(414/50321) = (30441/200000:ℝ) by norm_num,
      show (1+(414/50321))*(80273312923764575982575567969922137028562461/8794350485132093910361298000000000000000000)+((15227-8396+1:ℕ):ℝ)*(831889/10000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(392/10000))+(414/50321)*33 =
            (4467116117442242661529634804096367458601040176883/442540510762332097663290876658000000000000000000:ℝ) by norm_num] at a6
  have c0 := initial (t:=28142) ha (code 17755 28142) hx (by decide) (1340413/10000000) (192479133/78125000) (by norm_num)
  have t0 := plain (t:=28142) 1039 (1340413/10000000) (12811/2000000) (47773/5000000000) (192479133/78125000) (69665547/12500000)
    ha (code 17755 28142) hu Pack.warm hv row1_0 (by norm_num) (by decide) (by decide) (by norm_num) c0
  have t1 := group (t:=28142) 1040 1322 611 (319332231139/2500000000000) (36933/5000000) (5287089/5000000000) (453/10000)
      (72983/500000) (27098186599/5000000000) (1340413/10000000) (69665547/12500000) (337798731139/2500000000000) (31037931/5000000)
    ha hx Pack.warm hv row1_1 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 1322 611 453 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1039 683 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a0 t0
  have t2 := group (t:=28142) 1323 1857 790 (257063846811/2000000000000) (77201/10000000) (3412019/5000000000) (445/10000)
      (146699/1000000) (216188794031083602950591/36491500000000000000000) (337798731139/2500000000000) (31037931/5000000) (272504046811/2000000000000) (692356889/100000000)
    ha hx Pack.warm hv row1_2 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 1857 790 445 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1322 862 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a1 t1
  have t3 := group (t:=28142) 1858 2868 1127 (6472728379/50000000000) (15949/2000000) (3472707/10000000000) (446/10000)
      (147601/1000000) (8755001734840748485728259319/1338316639625000000000000000) (272504046811/2000000000000) (692356889/100000000) (6871453379/50000000000) (764049561/100000000)
    ha hx Pack.warm hv row1_3 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 2868 1127 446 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1857 1199 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a2 t2
  have t4 := group (t:=28142) 2869 4780 1765 (16267033303/125000000000) (4283/500000) (179/5000000000) (439/10000)
      (74317/500000) (2878912473160581613246263523180811/395073748650579250000000000000000) (6871453379/50000000000) (764049561/100000000) (17337783303/125000000000) (803537991/100000000)
    ha hx Pack.warm hv row1_4 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 4780 1765 439 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 2868 1837 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a3 t3
  have t5 := group (t:=28142) 4781 8395 2972 (33186590811/250000000000) (1401/200000) (1/78125000) (418/10000)
      (37441/250000) (479210251655827862561349916084795770743/58721391556930196244500000000000000000) (17337783303/125000000000) (803537991/100000000) (34937840811/250000000000) (209277403/25000000)
    ha hx Pack.warm hv row1_5 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 8395 2972 418 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 4780 3044 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a4 t4
  have t6 := group (t:=28142) 8396 15227 5252 (1344278163503/10000000000000) (62701/10000000) (1/400000000) (392/10000)
      (150963/1000000) (80273312923764575982575567969922137028562461/8794350485132093910361298000000000000000000) (34937840811/250000000000) (209277403/25000000) (1406979163503/10000000000000) (867965329/100000000)
    ha hx Pack.warm hv row1_6 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 15227 5252 392 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 8395 5324 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a5 t5
  have t7 := group (t:=28142) 15228 28141 9563 (169741459921/1250000000000) (57853/10000000) (0) (339/10000)
      (30441/200000) (4467116117442242661529634804096367458601040176883/442540510762332097663290876658000000000000000000) (1406979163503/10000000000000) (867965329/100000000) (176973084921/1250000000000) (896735857/100000000)
    ha hx Pack.warm hv row1_7 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 28141 9563 339 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 15227 9635 100 (by decide +kernel))
    (by norm_num) (by norm_num) (by norm_num) a6 t6
  exact finish ha (code 17755 28142) hu Pack.warm (by decide) (by norm_num) (by norm_num) t7

#print axioms budget1
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
