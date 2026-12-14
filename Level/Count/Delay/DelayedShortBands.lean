module

public import Level.Count.Delay.DelayedShortFirst
public import Level.Count.Delay.DelayedShortOuter
public import Level.Count.Delay.DelayedShortPartA
public import Level.Count.Delay.DelayedShortPartB
public import Level.Count.Delay.DelayedShortPartC
public import Level.Count.Delay.DelayedShortPartD
public import Level.Count.Delay.DelayedShortPartE
public import Level.Count.Delay.DelayedShortPartF
public import Level.Count.Delay.DelayedShortPartG
public import Level.Count.Delay.DelayedShortPartH
public import Level.Count.Delay.DelayedShortPartI
public import Level.Count.Delay.DelayedShortPartJ

/-! # Joining the forty dyadic cells into four angular bands -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short

theorem inner : Covered 0 0 4 :=
  (join (i := 0) (l := 4)
    (join (i := 0) (l := 5)
      (join (i := 0) (l := 6)
        (join (i := 0) (l := 7)
          (join (i := 0) (l := 8)
            (join (i := 0) (l := 9)
              (join (i := 0) (l := 10)
                (join (i := 0) (l := 11)
                  cell0at12
                  cell1at12)
                cell1at11)
              (join (i := 1) (l := 10)
                cell2at11
                cell3at11))
            (join (i := 1) (l := 9)
              cell2at10
              cell3at10))
          (join (i := 1) (l := 8)
            (join (i := 2) (l := 9)
              cell4at10
              cell5at10)
            cell3at9))
        (join (i := 1) (l := 7)
          (join (i := 2) (l := 8)
            cell4at9
            cell5at9)
          (join (i := 3) (l := 8)
            cell6at9
            cell7at9)))
      (join (i := 1) (l := 6)
        (join (i := 2) (l := 7)
          (join (i := 4) (l := 8)
            cell8at9
            cell9at9)
          cell5at8)
        (join (i := 3) (l := 7)
          cell6at8
          cell7at8)))
    (join (i := 1) (l := 5)
      (join (i := 2) (l := 6)
        (join (i := 4) (l := 7)
          cell8at8
          cell9at8)
        (join (i := 5) (l := 7)
          cell10at8
          cell11at8))
      (join (i := 3) (l := 6)
        cell6at7
        cell7at7)))

theorem middle : Covered 92 1 4 :=
  (join (i := 1) (l := 4)
    (join (i := 2) (l := 5)
      (join (i := 4) (l := 6)
        cell8at7
        cell9at7)
      (join (i := 5) (l := 6)
        cell10at7
        cell11at7))
    (join (i := 3) (l := 5)
      cell6at6
      cell7at6))

theorem outerLeft : Covered 41 1 3 :=
  (join (i := 1) (l := 3)
    (join (i := 2) (l := 4)
      (join (i := 4) (l := 5)
        cell8at6
        cell9at6)
      cell5at5)
    (join (i := 3) (l := 4)
      cell6at5
      cell7at5))

theorem outerRight : Covered 41 1 2 :=
  (join (i := 1) (l := 2)
    (join (i := 2) (l := 3)
      cell4at4
      cell5at4)
    (join (i := 3) (l := 3)
      cell6at4
      cell7at4))

end CollatzLocal.Narrow.Delayed.Short
end
