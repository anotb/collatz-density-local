module
public import FanTideLiftCharge
public import FanTideScalarRows
public import FanTideMomentBox
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Accumulate the final 72 dates in reverse clock order at exact prices in nats. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

namespace Cold

private def Pays (j : ℕ) (h f : ℝ) : Prop :=
  ∀ A : Finset ℕ, A.Nonempty → ∀ (r : ℕ → ℕ), (∀ x ∈ A, x%243=146) →
    ∀ i, charge A r i j ≤ h * Forecast.bits A r i + f

private def Budget (n : ℕ) (h p : ℝ) : Prop :=
  ∀ t : ℕ, n ≤ t → ∀ {A : Finset ℕ}, A.Nonempty → ∀ (r : ℕ → ℕ), (∀ x ∈ A, x%243=146) →
    (∑ i ∈ Ico (t-n) t, charge A r i (t-1-i)) ≤
      h * (∑ i ∈ Ico (t-n) t, Forecast.bits A r i) + p

private theorem one_date {j : ℕ} {a b c d e h f : ℝ}
    (hb : ∀ x : ℕ, x%243=146 → Box j x a b c d e) (hc : c ≤ 0)
    (hs : Scalar.Holds ((a-b+c)/2) ((d-e-c^2)/6) ((d+e)/6) ((a+b)/2) h 0 f) :
    Pays j h f := by
  intro A ha r hx i
  exact charge_plain ha r (fun x h₁ => by have h₂ := hx x h₁; omega)
    (fun x h₁ => hb x (hx x h₁)) hc hs

private theorem start (h : ℝ) : Budget 0 h 0 := by
  intro t ht A ha r hx
  simp

private theorem append_date {n : ℕ} {h p f : ℝ}
    (old : Budget n h p) (item : Pays n h f) : Budget (n+1) h (p+f) := by
  intro t ht A ha r hx
  have hlt : t-(n+1) < t := by omega
  rw [sum_eq_sum_Ico_succ_bot hlt, sum_eq_sum_Ico_succ_bot hlt,
    show t-(n+1)+1=t-n by omega, show t-1-(t-(n+1))=n by omega]
  have hprev := old t (show n ≤ t by omega) ha r hx
  have hlast := item A ha r hx (t-(n+1))
  linarith only [hprev,hlast]


private theorem pay0 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (1066535/67108864) (581490646365733/576460752303423488) (4777349/3221225472) (18222011/1073741824) h 0 f) : Pays 0 h f := by
  apply one_date Pack.box0 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay1 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (161909187/536870912) (23644218513071983/1729382256910270464) (4136953/3221225472) (11360865/1073741824) h 0 f) : Pays 1 h f := by
  apply one_date Pack.box1 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay2 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (-24373595/1073741824) (154501505771615/432345564227567616) (1251595/805306368) (15583377/1073741824) h 0 f) : Pays 2 h f := by
  apply one_date Pack.box2 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay3 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (19485197/134217728) (9772679511535/1688849860263936) (2001245/805306368) (15310611/536870912) h 0 f) : Pays 3 h f := by
  apply one_date Pack.box3 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay4 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (102272701/536870912) (1499106432306429/144115188075855872) (4688117/1610612736) (16418581/536870912) h 0 f) : Pays 4 h f := by
  apply one_date Pack.box4 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay5 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (167794411/1073741824) (3622869724769351/432345564227567616) (1067347/536870912) (15133767/1073741824) h 0 f) : Pays 5 h f := by
  apply one_date Pack.box5 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay6 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (-2609601/67108864) (-2509708102153/1688849860263936) (5132393/1610612736) (19107285/536870912) h 0 f) : Pays 6 h f := by
  apply one_date Pack.box6 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay7 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (47107005/536870912) (505489771561271/108086391056891904) (2565853/536870912) (31119127/536870912) h 0 f) : Pays 7 h f := by
  apply one_date Pack.box7 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay8 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (15506581/134217728) (9660751992959327/1729382256910270464) (17199331/3221225472) (76640597/1073741824) h 0 f) : Pays 8 h f := by
  apply one_date Pack.box8 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay9 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (7969865/134217728) (1291906758789575/432345564227567616) (9069317/1610612736) (18758379/268435456) h 0 f) : Pays 9 h f := by
  apply one_date Pack.box9 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay10 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (33906245/536870912) (1711606415704349/576460752303423488) (16653497/3221225472) (80573811/1073741824) h 0 f) : Pays 10 h f := by
  apply one_date Pack.box10 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay11 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (58079271/1073741824) (1191293908127087/432345564227567616) (3840809/536870912) (123308269/1073741824) h 0 f) : Pays 11 h f := by
  apply one_date Pack.box11 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay12 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (56060767/1073741824) (4000511001842663/1729382256910270464) (10043581/1610612736) (52049095/536870912) h 0 f) : Pays 12 h f := by
  apply one_date Pack.box12 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay13 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (32286463/536870912) (4498007959981895/1729382256910270464) (18288637/3221225472) (102877287/1073741824) h 0 f) : Pays 13 h f := by
  apply one_date Pack.box13 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay14 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (80746663/1073741824) (23542510270175/6755399441055744) (6521371/1073741824) (100716059/1073741824) h 0 f) : Pays 14 h f := by
  apply one_date Pack.box14 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay15 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (90906095/1073741824) (7429539099815519/1729382256910270464) (3661535/536870912) (28493953/268435456) h 0 f) : Pays 15 h f := by
  apply one_date Pack.box15 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay16 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (67423247/1073741824) (5077220401440079/1729382256910270464) (3564463/805306368) (9229071/134217728) h 0 f) : Pays 16 h f := by
  apply one_date Pack.box16 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay17 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (61832745/1073741824) (97801660338901/36028797018963968) (17522689/3221225472) (92437645/1073741824) h 0 f) : Pays 17 h f := by
  apply one_date Pack.box17 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay18 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (67996939/1073741824) (1272608215420375/432345564227567616) (8196983/1610612736) (85263283/1073741824) h 0 f) : Pays 18 h f := by
  apply one_date Pack.box18 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay19 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (278713/4194304) (341017623827039/108086391056891904) (16110103/3221225472) (42316803/536870912) h 0 f) : Pays 19 h f := by
  apply one_date Pack.box19 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay20 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (35312371/536870912) (5348176121458655/1729382256910270464) (1982333/402653184) (84494173/1073741824) h 0 f) : Pays 20 h f := by
  apply one_date Pack.box20 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay21 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (32144151/536870912) (1611557890259141/576460752303423488) (15018067/3221225472) (77129615/1073741824) h 0 f) : Pays 21 h f := by
  apply one_date Pack.box21 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay22 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (8429385/134217728) (433093918019909/144115188075855872) (6785/1572864) (18378089/268435456) h 0 f) : Pays 22 h f := by
  apply one_date Pack.box22 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay23 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (34693899/536870912) (4964779622965615/1729382256910270464) (15347167/3221225472) (80607545/1073741824) h 0 f) : Pays 23 h f := by
  apply one_date Pack.box23 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay24 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (35350463/536870912) (5276215545861535/1729382256910270464) (14344109/3221225472) (75596183/1073741824) h 0 f) : Pays 24 h f := by
  apply one_date Pack.box24 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay25 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (552007/8388608) (110360091749/35184372088832) (133955/33554432) (1098723/16777216) h 0 f) : Pays 25 h f := by
  apply one_date Pack.box25 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay26 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (1099987/16777216) (448197170309/140737488355328) (89065/25165824) (490465/8388608) h 0 f) : Pays 26 h f := by
  apply one_date Pack.box26 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay27 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (1114891/16777216) (1767881061261/562949953421312) (21373/6291456) (1713779/33554432) h 0 f) : Pays 27 h f := by
  apply one_date Pack.box27 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay28 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (1141431/16777216) (1760357070453/562949953421312) (106169/33554432) (1606227/33554432) h 0 f) : Pays 28 h f := by
  apply one_date Pack.box28 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay29 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2254143/33554432) (20939505671/6597069766656) (76229/25165824) (1391875/33554432) h 0 f) : Pays 29 h f := by
  apply one_date Pack.box29 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay30 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2237461/33554432) (1321083661271/422212465065984) (94037/33554432) (1301303/33554432) h 0 f) : Pays 30 h f := by
  apply one_date Pack.box30 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay31 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (269669/4194304) (449283000589/140737488355328) (257513/100663296) (613235/16777216) h 0 f) : Pays 31 h f := by
  apply one_date Pack.box31 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay32 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (559211/8388608) (1820867461357/562949953421312) (1279/524288) (1044857/33554432) h 0 f) : Pays 32 h f := by
  apply one_date Pack.box32 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay33 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2236313/33554432) (329803255727/105553116266496) (7363/3145728) (1040957/33554432) h 0 f) : Pays 33 h f := by
  apply one_date Pack.box33 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay34 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2213549/33554432) (1773246981205/562949953421312) (225467/100663296) (455795/16777216) h 0 f) : Pays 34 h f := by
  apply one_date Pack.box34 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay35 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2218891/33554432) (82813034047/26388279066624) (112585/50331648) (851403/33554432) h 0 f) : Pays 35 h f := by
  apply one_date Pack.box35 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay36 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2243999/33554432) (5374905165671/1688849860263936) (69627/33554432) (194031/8388608) h 0 f) : Pays 36 h f := by
  apply one_date Pack.box36 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay37 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2239437/33554432) (5344925482655/1688849860263936) (99271/50331648) (172289/8388608) h 0 f) : Pays 37 h f := by
  apply one_date Pack.box37 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay38 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (559925/8388608) (5373252461759/1688849860263936) (194335/100663296) (683139/33554432) h 0 f) : Pays 38 h f := by
  apply one_date Pack.box38 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay39 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2247513/33554432) (5355534592351/1688849860263936) (94897/50331648) (309365/16777216) h 0 f) : Pays 39 h f := by
  apply one_date Pack.box39 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay40 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (1115067/16777216) (5384517505831/1688849860263936) (186619/100663296) (598267/33554432) h 0 f) : Pays 40 h f := by
  apply one_date Pack.box40 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay41 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (1126253/16777216) (27856949053/8796093022208) (119/65536) (277895/16777216) h 0 f) : Pays 41 h f := by
  apply one_date Pack.box41 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay42 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (1128997/16777216) (5330313132647/1688849860263936) (89783/50331648) (526991/33554432) h 0 f) : Pays 42 h f := by
  apply one_date Pack.box42 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay43 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (560079/8388608) (334130709343/105553116266496) (88337/50331648) (248665/16777216) h 0 f) : Pays 43 h f := by
  apply one_date Pack.box43 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay44 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (140013/2097152) (20899786559/6597069766656) (88171/50331648) (60221/4194304) h 0 f) : Pays 44 h f := by
  apply one_date Pack.box44 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay45 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2240341/33554432) (334620079255/105553116266496) (58149/33554432) (456347/33554432) h 0 f) : Pays 45 h f := by
  apply one_date Pack.box45 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay46 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2233565/33554432) (1783002715013/562949953421312) (57599/33554432) (55955/4194304) h 0 f) : Pays 46 h f := by
  apply one_date Pack.box46 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay47 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2235039/33554432) (5345816736607/1688849860263936) (171403/100663296) (214691/16777216) h 0 f) : Pays 47 h f := by
  apply one_date Pack.box47 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay48 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2236263/33554432) (334771431263/105553116266496) (170705/100663296) (415273/33554432) h 0 f) : Pays 48 h f := by
  apply one_date Pack.box48 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay49 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (279865/4194304) (5346426365207/1688849860263936) (169579/100663296) (405031/33554432) h 0 f) : Pays 49 h f := by
  apply one_date Pack.box49 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay50 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (139849/2097152) (5219313071/1649267441664) (56259/33554432) (198731/16777216) h 0 f) : Pays 50 h f := by
  apply one_date Pack.box50 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay51 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2238821/33554432) (1779806353877/562949953421312) (84239/50331648) (194913/16777216) h 0 f) : Pays 51 h f := by
  apply one_date Pack.box51 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay52 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2241089/33554432) (333981380351/105553116266496) (167639/100663296) (381743/33554432) h 0 f) : Pays 52 h f := by
  apply one_date Pack.box52 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay53 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2243143/33554432) (1336075996543/422212465065984) (55707/33554432) (377971/33554432) h 0 f) : Pays 53 h f := by
  apply one_date Pack.box53 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay54 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (559943/8388608) (333977403503/105553116266496) (83449/50331648) (93261/8388608) h 0 f) : Pays 54 h f := by
  apply one_date Pack.box54 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay55 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (140089/2097152) (5342970645599/1688849860263936) (166519/100663296) (369073/33554432) h 0 f) : Pays 55 h f := by
  apply one_date Pack.box55 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay56 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2243041/33554432) (1739724421/549755813888) (166361/100663296) (364535/33554432) h 0 f) : Pays 56 h f := by
  apply one_date Pack.box56 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay57 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (1121311/16777216) (5343071387311/1688849860263936) (20767/12582912) (363109/33554432) h 0 f) : Pays 57 h f := by
  apply one_date Pack.box57 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay58 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2241903/33554432) (5342635179695/1688849860263936) (5189/3145728) (90217/8388608) h 0 f) : Pays 58 h f := by
  apply one_date Pack.box58 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay59 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2243277/33554432) (5343718661383/1688849860263936) (82981/50331648) (89723/8388608) h 0 f) : Pays 59 h f := by
  apply one_date Pack.box59 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay60 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (560833/8388608) (5343164006767/1688849860263936) (41459/25165824) (357473/33554432) h 0 f) : Pays 60 h f := by
  apply one_date Pack.box60 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay61 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2243513/33554432) (1780938849621/562949953421312) (27617/16777216) (11131/1048576) h 0 f) : Pays 61 h f := by
  apply one_date Pack.box61 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay62 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (560815/8388608) (1335551652743/422212465065984) (165607/100663296) (177579/16777216) h 0 f) : Pays 62 h f := by
  apply one_date Pack.box62 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay63 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (560847/8388608) (1335379266119/422212465065984) (165505/100663296) (176803/16777216) h 0 f) : Pays 63 h f := by
  apply one_date Pack.box63 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay64 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (560745/8388608) (5341327900511/1688849860263936) (165425/100663296) (352783/33554432) h 0 f) : Pays 64 h f := by
  apply one_date Pack.box64 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay65 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (1121309/16777216) (5341284444031/1688849860263936) (165367/100663296) (352439/33554432) h 0 f) : Pays 65 h f := by
  apply one_date Pack.box65 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay66 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (70105/1048576) (5341124555855/1688849860263936) (165305/100663296) (351661/33554432) h 0 f) : Pays 66 h f := by
  apply one_date Pack.box66 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay67 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (560819/8388608) (5340629123287/1688849860263936) (165277/100663296) (351233/33554432) h 0 f) : Pays 67 h f := by
  apply one_date Pack.box67 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay68 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2243413/33554432) (445059032869/140737488355328) (165211/100663296) (350451/33554432) h 0 f) : Pays 68 h f := by
  apply one_date Pack.box68 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay69 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (2243333/33554432) (1335244207471/422212465065984) (55057/33554432) (350025/33554432) h 0 f) : Pays 69 h f := by
  apply one_date Pack.box69 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay70 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (280417/4194304) (1780382511381/562949953421312) (165149/100663296) (349705/33554432) h 0 f) : Pays 70 h f := by
  apply one_date Pack.box70 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem pay71 [Pack.HighBounds] {h f : ℝ}
    (hs : Scalar.Holds (13369/200000) (189660991/60000000000) (979/600000) (1039/100000) h 0 f) : Pays 71 h f := by
  apply one_date Pack.box71 (by norm_num)
  convert hs using 1 <;> norm_num

private theorem part1_12 [Pack.HighBounds] : Budget 12 (34293/250000) (9259079897/10000000000) := by
  have s0 := start (34293/250000)
  have s1 := append_date s0 (pay0 Scalar.holds1_7)
  have s2 := append_date s1 (pay1 Scalar.holds1_8)
  have s3 := append_date s2 (pay2 Scalar.holds1_9)
  have s4 := append_date s3 (pay3 Scalar.holds1_10)
  have s5 := append_date s4 (pay4 Scalar.holds1_11)
  have s6 := append_date s5 (pay5 Scalar.holds1_12)
  have s7 := append_date s6 (pay6 Scalar.holds1_13)
  have s8 := append_date s7 (pay7 Scalar.holds1_14)
  have s9 := append_date s8 (pay8 Scalar.holds1_15)
  have s10 := append_date s9 (pay9 Scalar.holds1_16)
  have s11 := append_date s10 (pay10 Scalar.holds1_17)
  have s12 := append_date s11 (pay11 Scalar.holds1_18)
  convert s12 using 1
  norm_num

private theorem part1_24 [Pack.HighBounds] : Budget 24 (34293/250000) (4304510579/2500000000) := by
  have s12 := part1_12
  have s13 := append_date s12 (pay12 Scalar.holds1_19)
  have s14 := append_date s13 (pay13 Scalar.holds1_20)
  have s15 := append_date s14 (pay14 Scalar.holds1_21)
  have s16 := append_date s15 (pay15 Scalar.holds1_22)
  have s17 := append_date s16 (pay16 Scalar.holds1_23)
  have s18 := append_date s17 (pay17 Scalar.holds1_24)
  have s19 := append_date s18 (pay18 Scalar.holds1_25)
  have s20 := append_date s19 (pay19 Scalar.holds1_26)
  have s21 := append_date s20 (pay20 Scalar.holds1_27)
  have s22 := append_date s21 (pay21 Scalar.holds1_28)
  have s23 := append_date s22 (pay22 Scalar.holds1_29)
  have s24 := append_date s23 (pay23 Scalar.holds1_30)
  convert s24 using 1
  norm_num

private theorem part1_36 [Pack.HighBounds] : Budget 36 (34293/250000) (10436210709/5000000000) := by
  have s24 := part1_24
  have s25 := append_date s24 (pay24 Scalar.holds1_31)
  have s26 := append_date s25 (pay25 Scalar.holds1_32)
  have s27 := append_date s26 (pay26 Scalar.holds1_33)
  have s28 := append_date s27 (pay27 Scalar.holds1_34)
  have s29 := append_date s28 (pay28 Scalar.holds1_35)
  have s30 := append_date s29 (pay29 Scalar.holds1_36)
  have s31 := append_date s30 (pay30 Scalar.holds1_37)
  have s32 := append_date s31 (pay31 Scalar.holds1_38)
  have s33 := append_date s32 (pay32 Scalar.holds1_39)
  have s34 := append_date s33 (pay33 Scalar.holds1_40)
  have s35 := append_date s34 (pay34 Scalar.holds1_41)
  have s36 := append_date s35 (pay35 Scalar.holds1_42)
  convert s36 using 1
  norm_num

private theorem part1_48 [Pack.HighBounds] : Budget 48 (34293/250000) (685455151/312500000) := by
  have s36 := part1_36
  have s37 := append_date s36 (pay36 Scalar.holds1_43)
  have s38 := append_date s37 (pay37 Scalar.holds1_44)
  have s39 := append_date s38 (pay38 Scalar.holds1_45)
  have s40 := append_date s39 (pay39 Scalar.holds1_46)
  have s41 := append_date s40 (pay40 Scalar.holds1_47)
  have s42 := append_date s41 (pay41 Scalar.holds1_48)
  have s43 := append_date s42 (pay42 Scalar.holds1_49)
  have s44 := append_date s43 (pay43 Scalar.holds1_50)
  have s45 := append_date s44 (pay44 Scalar.holds1_51)
  have s46 := append_date s45 (pay45 Scalar.holds1_52)
  have s47 := append_date s46 (pay46 Scalar.holds1_53)
  have s48 := append_date s47 (pay47 Scalar.holds1_54)
  convert s48 using 1
  norm_num

private theorem part1_60 [Pack.HighBounds] : Budget 60 (34293/250000) (22554770917/10000000000) := by
  have s48 := part1_48
  have s49 := append_date s48 (pay48 Scalar.holds1_55)
  have s50 := append_date s49 (pay49 Scalar.holds1_56)
  have s51 := append_date s50 (pay50 Scalar.holds1_57)
  have s52 := append_date s51 (pay51 Scalar.holds1_58)
  have s53 := append_date s52 (pay52 Scalar.holds1_59)
  have s54 := append_date s53 (pay53 Scalar.holds1_60)
  have s55 := append_date s54 (pay54 Scalar.holds1_61)
  have s56 := append_date s55 (pay55 Scalar.holds1_62)
  have s57 := append_date s56 (pay56 Scalar.holds1_63)
  have s58 := append_date s57 (pay57 Scalar.holds1_64)
  have s59 := append_date s58 (pay58 Scalar.holds1_65)
  have s60 := append_date s59 (pay59 Scalar.holds1_66)
  convert s60 using 1
  norm_num

private theorem part1_72 [Pack.HighBounds] : Budget 72 (34293/250000) (2889773793/1250000000) := by
  have s60 := part1_60
  have s61 := append_date s60 (pay60 Scalar.holds1_67)
  have s62 := append_date s61 (pay61 Scalar.holds1_68)
  have s63 := append_date s62 (pay62 Scalar.holds1_69)
  have s64 := append_date s63 (pay63 Scalar.holds1_70)
  have s65 := append_date s64 (pay64 Scalar.holds1_71)
  have s66 := append_date s65 (pay65 Scalar.holds1_72)
  have s67 := append_date s66 (pay66 Scalar.holds1_73)
  have s68 := append_date s67 (pay67 Scalar.holds1_74)
  have s69 := append_date s68 (pay68 Scalar.holds1_75)
  have s70 := append_date s69 (pay69 Scalar.holds1_76)
  have s71 := append_date s70 (pay70 Scalar.holds1_77)
  have s72 := append_date s71 (pay71 Scalar.holds1_78)
  convert s72 using 1
  norm_num

private theorem part2_12 [Pack.HighBounds] : Budget 12 (14837/100000) (1728489827/2000000000) := by
  have s0 := start (14837/100000)
  have s1 := append_date s0 (pay0 Scalar.holds2_7)
  have s2 := append_date s1 (pay1 Scalar.holds2_8)
  have s3 := append_date s2 (pay2 Scalar.holds2_9)
  have s4 := append_date s3 (pay3 Scalar.holds2_10)
  have s5 := append_date s4 (pay4 Scalar.holds2_11)
  have s6 := append_date s5 (pay5 Scalar.holds2_12)
  have s7 := append_date s6 (pay6 Scalar.holds2_13)
  have s8 := append_date s7 (pay7 Scalar.holds2_14)
  have s9 := append_date s8 (pay8 Scalar.holds2_15)
  have s10 := append_date s9 (pay9 Scalar.holds2_16)
  have s11 := append_date s10 (pay10 Scalar.holds2_17)
  have s12 := append_date s11 (pay11 Scalar.holds2_18)
  convert s12 using 1
  norm_num

private theorem part2_24 [Pack.HighBounds] : Budget 24 (14837/100000) (15891673151/10000000000) := by
  have s12 := part2_12
  have s13 := append_date s12 (pay12 Scalar.holds2_19)
  have s14 := append_date s13 (pay13 Scalar.holds2_20)
  have s15 := append_date s14 (pay14 Scalar.holds2_21)
  have s16 := append_date s15 (pay15 Scalar.holds2_22)
  have s17 := append_date s16 (pay16 Scalar.holds2_23)
  have s18 := append_date s17 (pay17 Scalar.holds2_24)
  have s19 := append_date s18 (pay18 Scalar.holds2_25)
  have s20 := append_date s19 (pay19 Scalar.holds2_26)
  have s21 := append_date s20 (pay20 Scalar.holds2_27)
  have s22 := append_date s21 (pay21 Scalar.holds2_28)
  have s23 := append_date s22 (pay22 Scalar.holds2_29)
  have s24 := append_date s23 (pay23 Scalar.holds2_30)
  convert s24 using 1
  norm_num

private theorem part2_36 [Pack.HighBounds] : Budget 36 (14837/100000) (19029693411/10000000000) := by
  have s24 := part2_24
  have s25 := append_date s24 (pay24 Scalar.holds2_31)
  have s26 := append_date s25 (pay25 Scalar.holds2_32)
  have s27 := append_date s26 (pay26 Scalar.holds2_33)
  have s28 := append_date s27 (pay27 Scalar.holds2_34)
  have s29 := append_date s28 (pay28 Scalar.holds2_35)
  have s30 := append_date s29 (pay29 Scalar.holds2_36)
  have s31 := append_date s30 (pay30 Scalar.holds2_37)
  have s32 := append_date s31 (pay31 Scalar.holds2_38)
  have s33 := append_date s32 (pay32 Scalar.holds2_39)
  have s34 := append_date s33 (pay33 Scalar.holds2_40)
  have s35 := append_date s34 (pay34 Scalar.holds2_41)
  have s36 := append_date s35 (pay35 Scalar.holds2_42)
  convert s36 using 1
  norm_num

private theorem part2_48 [Pack.HighBounds] : Budget 48 (14837/100000) (4949963759/2500000000) := by
  have s36 := part2_36
  have s37 := append_date s36 (pay36 Scalar.holds2_43)
  have s38 := append_date s37 (pay37 Scalar.holds2_44)
  have s39 := append_date s38 (pay38 Scalar.holds2_45)
  have s40 := append_date s39 (pay39 Scalar.holds2_46)
  have s41 := append_date s40 (pay40 Scalar.holds2_47)
  have s42 := append_date s41 (pay41 Scalar.holds2_48)
  have s43 := append_date s42 (pay42 Scalar.holds2_49)
  have s44 := append_date s43 (pay43 Scalar.holds2_50)
  have s45 := append_date s44 (pay44 Scalar.holds2_51)
  have s46 := append_date s45 (pay45 Scalar.holds2_52)
  have s47 := append_date s46 (pay46 Scalar.holds2_53)
  have s48 := append_date s47 (pay47 Scalar.holds2_54)
  convert s48 using 1
  norm_num

private theorem part2_60 [Pack.HighBounds] : Budget 60 (14837/100000) (2020254443/1000000000) := by
  have s48 := part2_48
  have s49 := append_date s48 (pay48 Scalar.holds2_55)
  have s50 := append_date s49 (pay49 Scalar.holds2_56)
  have s51 := append_date s50 (pay50 Scalar.holds2_57)
  have s52 := append_date s51 (pay51 Scalar.holds2_58)
  have s53 := append_date s52 (pay52 Scalar.holds2_59)
  have s54 := append_date s53 (pay53 Scalar.holds2_60)
  have s55 := append_date s54 (pay54 Scalar.holds2_61)
  have s56 := append_date s55 (pay55 Scalar.holds2_62)
  have s57 := append_date s56 (pay56 Scalar.holds2_63)
  have s58 := append_date s57 (pay57 Scalar.holds2_64)
  have s59 := append_date s58 (pay58 Scalar.holds2_65)
  have s60 := append_date s59 (pay59 Scalar.holds2_66)
  convert s60 using 1
  norm_num

private theorem part2_72 [Pack.HighBounds] : Budget 72 (14837/100000) (5139982133/2500000000) := by
  have s60 := part2_60
  have s61 := append_date s60 (pay60 Scalar.holds2_67)
  have s62 := append_date s61 (pay61 Scalar.holds2_68)
  have s63 := append_date s62 (pay62 Scalar.holds2_69)
  have s64 := append_date s63 (pay63 Scalar.holds2_70)
  have s65 := append_date s64 (pay64 Scalar.holds2_71)
  have s66 := append_date s65 (pay65 Scalar.holds2_72)
  have s67 := append_date s66 (pay66 Scalar.holds2_73)
  have s68 := append_date s67 (pay67 Scalar.holds2_74)
  have s69 := append_date s68 (pay68 Scalar.holds2_75)
  have s70 := append_date s69 (pay69 Scalar.holds2_76)
  have s71 := append_date s70 (pay70 Scalar.holds2_77)
  have s72 := append_date s71 (pay71 Scalar.holds2_78)
  convert s72 using 1
  norm_num

end Cold

theorem cold1 [Pack.HighBounds] {t : ℕ} (ht : 72 ≤ t) {A : Finset ℕ} (ha : A.Nonempty)
    (r : ℕ → ℕ) (hx : ∀ x ∈ A, x%243=146) :
    (∑ i ∈ Ico (t-72) t, charge A r i (t-1-i)) ≤
      (34293/250000) * (∑ i ∈ Ico (t-72) t, Forecast.bits A r i) + (2889773793/1250000000) :=
  Cold.part1_72 t ht ha r hx

theorem cold2 [Pack.HighBounds] {t : ℕ} (ht : 72 ≤ t) {A : Finset ℕ} (ha : A.Nonempty)
    (r : ℕ → ℕ) (hx : ∀ x ∈ A, x%243=146) :
    (∑ i ∈ Ico (t-72) t, charge A r i (t-1-i)) ≤
      (14837/100000) * (∑ i ∈ Ico (t-72) t, Forecast.bits A r i) + (5139982133/2500000000) :=
  Cold.part2_72 t ht ha r hx

#print axioms cold1
#print axioms cold2
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
