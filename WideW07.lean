module
public import WideD0700
public import WideD0701
public import WideD0702
public import WideD0703
public import WideD0704
public import WideD0705
public import WideD0706
public import WideD0707
public import WideD0708
public import WideD0709
public import WideD0710
public import WideD0711

/-! Credit 7. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide

noncomputable def full7 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then WideD0700.read (h/9) else WideD0701.read (h/9)) else (if (h%9) < 3 then WideD0702.read (h/9) else WideD0703.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then WideD0704.read (h/9) else WideD0705.read (h/9)) else (if (h%9) < 7 then WideD0706.read (h/9) else (if (h%9) < 8 then WideD0707.read (h/9) else WideD0708.read (h/9)))))
noncomputable def low7 (h : Nat) :=
  (if (h%3) < 1 then WideD0709.read (h/3) else (if (h%3) < 2 then WideD0710.read (h/3) else WideD0711.read (h/3)))
#print axioms full7
#print axioms low7
end CollatzLocal.Narrow.RangePlus.Wide
end
