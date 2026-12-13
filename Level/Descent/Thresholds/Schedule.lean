module

public import Level.Descent.Thresholds.Add

/-! The rank intervals from 238,000 bits down to 2,928 bits. -/

@[expose] public section
namespace CollatzLocal.Descent.Record
open Finset CollatzPosDens.Level.FixedTime

open CollatzLocal.Rival CollatzLocal.Slide

/-- The 30 rows of the descent. The second number is the error for one row. -/
theorem full_budget : Budget 238000 50298 := by
  have v0 : Budget 2928 0 := begin_budget
  have v1 : Budget 3133 537 :=
    enlarge (b := 3133) (h := 537) v0 (by decide) (by decide)
  have v2 : Budget 3370 1094 :=
    enlarge (b := 3370) (h := 557) v1 (by decide) (by decide)
  have v3 : Budget 3644 1674 :=
    enlarge (b := 3644) (h := 580) v2 (by decide) (by decide)
  have v4 : Budget 3964 2278 :=
    enlarge (b := 3964) (h := 604) v3 (by decide) (by decide)
  have v5 : Budget 4337 2910 :=
    enlarge (b := 4337) (h := 632) v4 (by decide) (by decide)
  have v6 : Budget 4773 3573 :=
    enlarge (b := 4773) (h := 663) v5 (by decide) (by decide)
  have v7 : Budget 5285 4271 :=
    enlarge (b := 5285) (h := 698) v6 (by decide) (by decide)
  have v8 : Budget 5888 5007 :=
    enlarge (b := 5888) (h := 736) v7 (by decide) (by decide)
  have v9 : Budget 6601 5787 :=
    enlarge (b := 6601) (h := 780) v8 (by decide) (by decide)
  have v10 : Budget 7447 6615 :=
    enlarge (b := 7447) (h := 828) v9 (by decide) (by decide)
  have v11 : Budget 8453 7497 :=
    enlarge (b := 8453) (h := 882) v10 (by decide) (by decide)
  have v12 : Budget 9653 8440 :=
    enlarge (b := 9653) (h := 943) v11 (by decide) (by decide)
  have v13 : Budget 11089 9451 :=
    enlarge (b := 11089) (h := 1011) v12 (by decide) (by decide)
  have v14 : Budget 12814 10537 :=
    enlarge (b := 12814) (h := 1086) v13 (by decide) (by decide)
  have v15 : Budget 14892 11708 :=
    enlarge (b := 14892) (h := 1171) v14 (by decide) (by decide)
  have v16 : Budget 17401 12974 :=
    enlarge (b := 17401) (h := 1266) v15 (by decide) (by decide)
  have v17 : Budget 20440 14346 :=
    enlarge (b := 20440) (h := 1372) v16 (by decide) (by decide)
  have v18 : Budget 24131 15836 :=
    enlarge (b := 24131) (h := 1490) v17 (by decide) (by decide)
  have v19 : Budget 28625 17459 :=
    enlarge (b := 28625) (h := 1623) v18 (by decide) (by decide)
  have v20 : Budget 34108 19231 :=
    enlarge (b := 34108) (h := 1772) v19 (by decide) (by decide)
  have v21 : Budget 40814 21169 :=
    enlarge (b := 40814) (h := 1938) v20 (by decide) (by decide)
  have v22 : Budget 49033 23293 :=
    enlarge (b := 49033) (h := 2124) v21 (by decide) (by decide)
  have v23 : Budget 59125 25626 :=
    enlarge (b := 59125) (h := 2333) v22 (by decide) (by decide)
  have v24 : Budget 71540 28192 :=
    enlarge (b := 71540) (h := 2566) v23 (by decide) (by decide)
  have v25 : Budget 86839 31019 :=
    enlarge (b := 86839) (h := 2827) v24 (by decide) (by decide)
  have v26 : Budget 105720 34138 :=
    enlarge (b := 105720) (h := 3119) v25 (by decide) (by decide)
  have v27 : Budget 129056 37584 :=
    enlarge (b := 129056) (h := 3446) v26 (by decide) (by decide)
  have v28 : Budget 157936 41396 :=
    enlarge (b := 157936) (h := 3812) v27 (by decide) (by decide)
  have v29 : Budget 193719 45618 :=
    enlarge (b := 193719) (h := 4222) v28 (by decide) (by decide)
  have v30 : Budget 238000 50298 :=
    enlarge (b := 238000) (h := 4680) v29 (by decide) (by decide)
  intro x t h
  exact v30 h

end CollatzLocal.Descent.Record
end
