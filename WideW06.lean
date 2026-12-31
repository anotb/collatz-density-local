module
public import WideD0600
public import WideD0601
public import WideD0602
public import WideD0603
public import WideD0604
public import WideD0605
public import WideD0606
public import WideD0607
public import WideD0608
public import WideD0609
public import WideD0610
public import WideD0611

/-! Credit 6. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide

noncomputable def full6 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then WideD0600.read (h/9) else WideD0601.read (h/9)) else (if (h%9) < 3 then WideD0602.read (h/9) else WideD0603.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then WideD0604.read (h/9) else WideD0605.read (h/9)) else (if (h%9) < 7 then WideD0606.read (h/9) else (if (h%9) < 8 then WideD0607.read (h/9) else WideD0608.read (h/9)))))
noncomputable def low6 (h : Nat) :=
  (if (h%3) < 1 then WideD0609.read (h/3) else (if (h%3) < 2 then WideD0610.read (h/3) else WideD0611.read (h/3)))
#print axioms full6
#print axioms low6
end CollatzLocal.Narrow.RangePlus.Wide
end
