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

private theorem line1_0 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (72983/500000) (0) (16069381/5000000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (72983/500000) (0) (16069381/5000000000)
      (8049/4000) (497/1000) (1234813/5000000) (1) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line1_1 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (10340033117/72983000000) (733/145966) (4457459/5000000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (10340033117/72983000000) (733/145966) (4457459/5000000000)
      (155669/100000) (1241/2500) (24639277/100000000) (933931/1562500) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line1_2 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (20750919099/146699000000) (902/146699) (5974983/10000000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (20750919099/146699000000) (902/146699) (5974983/10000000000)
      (70407/50000) (4677/10000) (10937669/50000000) (21689053/50000000) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line1_3 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (10452763517/73800500000) (1033/147601) (4054481/10000000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (10452763517/73800500000) (1033/147601) (4054481/10000000000)
      (3267/2500) (2181/5000) (9514603/50000000) (32497631/100000000) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line1_4 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (2641252797/18579250000) (565/74317) (333273/1250000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (2641252797/18579250000) (565/74317) (333273/1250000000)
      (31111/25000) (4011/10000) (4021703/25000000) (4982411/20000000) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line1_5 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (5352455683/37441000000) (1199/149764) (805881/5000000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (5352455683/37441000000) (1199/149764) (805881/5000000000)
      (121079/100000) (3603/10000) (2596617/20000000) (9517207/50000000) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line1_6 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (1449021561/10064200000) (414/50321) (831889/10000000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (1449021561/10064200000) (414/50321) (831889/10000000000)
      (60077/50000) (623/2000) (1940373/20000000) (14007521/100000000) = true by decide +kernel)
  push_cast at h
  exact h

private theorem line1_7 : Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (2210407489/15220500000) (1253/152205) (320247/10000000000) := by
  have h := Scalar.certified (show Scalar.check (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) (2210407489/15220500000) (1253/152205) (320247/10000000000)
      (122133/100000) (629/2500) (6328793/100000000) (4720277/50000000) = true by decide +kernel)
  push_cast at h
  exact h

theorem budget1 [Pack.HighBounds] : Budget 17755 28142 (76729/500000) (367335563598551920530317759656674904202413742203182097/33678439220290378462420593940865445000000000000000000) := by
  intro A ha hx inj
  have hu (x) (h : x ∈ A) := mask146_unit (hx x h)
  have ht : 3^17755 ≤ 2^28142 := by decide +kernel
  have hc := cold1 (t:=28142) (by decide) ha (code 17755 28142) hx
  have hn : (0:ℝ) ≤ ∑ i ∈ Ico (28142-72) 28142, Forecast.bits A (code 17755 28142) i :=
    sum_nonneg fun i _ => Forecast.bits_nonneg _ _ _
  have init := hc.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (by norm_num : (34293/250000:ℝ) ≤ (72983/500000)) hn) _)
  have a0 := group_plain (l:=17755) (t:=28142) 73 1039 (72983/500000) (16069381/5000000000) (2889773793/1250000000)
    ha hu Pack.warm line1_0 (by decide) (by decide) (by decide) init
  rw [show (2889773793/1250000000) + ((1039-73+1:ℕ):ℝ)*(16069381/5000000000) = (27098186599/5000000000:ℝ) by norm_num] at a0
  have a1 := group (t:=28142) 1040 1322 611 (10340033117/72983000000) (733/145966) (72983/500000) (4457459/5000000000) (453/10000) (27098186599/5000000000)
    ha hx Pack.warm line1_1 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 1322 611 453 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1039 683 100 (by decide +kernel)) (by norm_num) a0
  rw [show (10340033117/72983000000)+(733/145966) = (146699/1000000:ℝ) by norm_num,
      show (1+(733/145966))*(27098186599/5000000000)+((1322-1040+1:ℕ):ℝ)*(4457459/5000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(453/10000))+(733/145966)*33 =
            (216188794031083602950591/36491500000000000000000:ℝ) by norm_num] at a1
  have a2 := group (t:=28142) 1323 1857 790 (20750919099/146699000000) (902/146699) (146699/1000000) (5974983/10000000000) (445/10000) (216188794031083602950591/36491500000000000000000)
    ha hx Pack.warm line1_2 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 1857 790 445 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1322 862 100 (by decide +kernel)) (by norm_num) a1
  rw [show (20750919099/146699000000)+(902/146699) = (147601/1000000:ℝ) by norm_num,
      show (1+(902/146699))*(216188794031083602950591/36491500000000000000000)+((1857-1323+1:ℕ):ℝ)*(5974983/10000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(445/10000))+(902/146699)*33 =
            (8755001734840748485728259319/1338316639625000000000000000:ℝ) by norm_num] at a2
  have a3 := group (t:=28142) 1858 2868 1127 (10452763517/73800500000) (1033/147601) (147601/1000000) (4054481/10000000000) (446/10000) (8755001734840748485728259319/1338316639625000000000000000)
    ha hx Pack.warm line1_3 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 2868 1127 446 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 1857 1199 100 (by decide +kernel)) (by norm_num) a2
  rw [show (10452763517/73800500000)+(1033/147601) = (74317/500000:ℝ) by norm_num,
      show (1+(1033/147601))*(8755001734840748485728259319/1338316639625000000000000000)+((2868-1858+1:ℕ):ℝ)*(4054481/10000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(446/10000))+(1033/147601)*33 =
            (2878912473160581613246263523180811/395073748650579250000000000000000:ℝ) by norm_num] at a3
  have a4 := group (t:=28142) 2869 4780 1765 (2641252797/18579250000) (565/74317) (74317/500000) (333273/1250000000) (439/10000) (2878912473160581613246263523180811/395073748650579250000000000000000)
    ha hx Pack.warm line1_4 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 4780 1765 439 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 2868 1837 100 (by decide +kernel)) (by norm_num) a3
  rw [show (2641252797/18579250000)+(565/74317) = (37441/250000:ℝ) by norm_num,
      show (1+(565/74317))*(2878912473160581613246263523180811/395073748650579250000000000000000)+((4780-2869+1:ℕ):ℝ)*(333273/1250000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(439/10000))+(565/74317)*33 =
            (479210251655827862561349916084795770743/58721391556930196244500000000000000000:ℝ) by norm_num] at a4
  have a5 := group (t:=28142) 4781 8395 2972 (5352455683/37441000000) (1199/149764) (37441/250000) (805881/5000000000) (418/10000) (479210251655827862561349916084795770743/58721391556930196244500000000000000000)
    ha hx Pack.warm line1_5 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 8395 2972 418 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 4780 3044 100 (by decide +kernel)) (by norm_num) a4
  rw [show (5352455683/37441000000)+(1199/149764) = (150963/1000000:ℝ) by norm_num,
      show (1+(1199/149764))*(479210251655827862561349916084795770743/58721391556930196244500000000000000000)+((8395-4781+1:ℕ):ℝ)*(805881/5000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(418/10000))+(1199/149764)*33 =
            (80273312923764575982575567969922137028562461/8794350485132093910361298000000000000000000:ℝ) by norm_num] at a5
  have a6 := group (t:=28142) 8396 15227 5252 (1449021561/10064200000) (414/50321) (150963/1000000) (831889/10000000000) (392/10000) (80273312923764575982575567969922137028562461/8794350485132093910361298000000000000000000)
    ha hx Pack.warm line1_6 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 15227 5252 392 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 8395 5324 100 (by decide +kernel)) (by norm_num) a5
  rw [show (1449021561/10064200000)+(414/50321) = (30441/200000:ℝ) by norm_num,
      show (1+(414/50321))*(80273312923764575982575567969922137028562461/8794350485132093910361298000000000000000000)+((15227-8396+1:ℕ):ℝ)*(831889/10000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(392/10000))+(414/50321)*33 =
            (4467116117442242661529634804096367458601040176883/442540510762332097663290876658000000000000000000:ℝ) by norm_num] at a6
  have a7 := group (t:=28142) 15228 28142 9563 (2210407489/15220500000) (1253/152205) (30441/200000) (320247/10000000000) (339/10000) (4467116117442242661529634804096367458601040176883/442540510762332097663290876658000000000000000000)
    ha hx Pack.warm line1_7 (by norm_num) (by decide) (by decide) (by decide)
    (by simpa only [Nat.cast_ofNat] using prob_of_nat 28142 9563 339 (by decide +kernel))
    (by decide) ht (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by simpa only [Nat.cast_ofNat,topRank,Nat.reduceSub,Nat.reduceAdd,show (100:ℝ)/10000=1/100 by norm_num]
      using prob_of_nat 15227 9635 100 (by decide +kernel)) (by norm_num) a6
  rw [show (2210407489/15220500000)+(1253/152205) = (76729/500000:ℝ) by norm_num,
      show (1+(1253/152205))*(4467116117442242661529634804096367458601040176883/442540510762332097663290876658000000000000000000)+((28142-15228+1:ℕ):ℝ)*(320247/10000000000)+
          (1039/100000)*(1159748718/1000000000)*(109*(339/10000))+(1253/152205)*33 =
            (367335563598551920530317759656674904202413742203182097/33678439220290378462420593940865445000000000000000000:ℝ) by norm_num] at a7
  have eq (n : ℕ) : Ico 0 n = range n := by ext x; simp
  rw [Nat.sub_self,eq] at a7
  exact a7

#print axioms budget1
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end
