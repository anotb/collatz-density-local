module
public import WideD0100
public import WideD0101
public import WideD0102
public import WideD0103
public import WideD0104
public import WideD0105
public import WideD0106
public import WideD0107
public import WideD0108
public import WideD0109
public import WideD0110
public import WideD0111

/-! Credit 1. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide

noncomputable def full1 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then WideD0100.read (h/9) else WideD0101.read (h/9)) else (if (h%9) < 3 then WideD0102.read (h/9) else WideD0103.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then WideD0104.read (h/9) else WideD0105.read (h/9)) else (if (h%9) < 7 then WideD0106.read (h/9) else (if (h%9) < 8 then WideD0107.read (h/9) else WideD0108.read (h/9)))))
noncomputable def low1 (h : Nat) :=
  (if (h%3) < 1 then WideD0109.read (h/3) else (if (h%3) < 2 then WideD0110.read (h/3) else WideD0111.read (h/3)))
#print axioms full1
#print axioms low1
end CollatzLocal.Narrow.RangePlus.Wide
end
