module
public import WideD0000
public import WideD0001
public import WideD0002
public import WideD0003
public import WideD0004
public import WideD0005
public import WideD0006
public import WideD0007
public import WideD0008
public import WideD0009
public import WideD0010
public import WideD0011

/-! Credit 0. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide

noncomputable def full0 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then WideD0000.read (h/9) else WideD0001.read (h/9)) else (if (h%9) < 3 then WideD0002.read (h/9) else WideD0003.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then WideD0004.read (h/9) else WideD0005.read (h/9)) else (if (h%9) < 7 then WideD0006.read (h/9) else (if (h%9) < 8 then WideD0007.read (h/9) else WideD0008.read (h/9)))))
noncomputable def low0 (h : Nat) :=
  (if (h%3) < 1 then WideD0009.read (h/3) else (if (h%3) < 2 then WideD0010.read (h/3) else WideD0011.read (h/3)))
#print axioms full0
#print axioms low0
end CollatzLocal.Narrow.RangePlus.Wide
end
