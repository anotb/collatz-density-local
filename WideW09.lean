module
public import WideD0900
public import WideD0901
public import WideD0902
public import WideD0903
public import WideD0904
public import WideD0905
public import WideD0906
public import WideD0907
public import WideD0908
public import WideD0909
public import WideD0910
public import WideD0911

/-! Credit 9. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide

noncomputable def full9 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then WideD0900.read (h/9) else WideD0901.read (h/9)) else (if (h%9) < 3 then WideD0902.read (h/9) else WideD0903.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then WideD0904.read (h/9) else WideD0905.read (h/9)) else (if (h%9) < 7 then WideD0906.read (h/9) else (if (h%9) < 8 then WideD0907.read (h/9) else WideD0908.read (h/9)))))
noncomputable def low9 (h : Nat) :=
  (if (h%3) < 1 then WideD0909.read (h/3) else (if (h%3) < 2 then WideD0910.read (h/3) else WideD0911.read (h/3)))
#print axioms full9
#print axioms low9
end CollatzLocal.Narrow.RangePlus.Wide
end
