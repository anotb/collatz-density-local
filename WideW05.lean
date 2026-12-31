module
public import WideD0500
public import WideD0501
public import WideD0502
public import WideD0503
public import WideD0504
public import WideD0505
public import WideD0506
public import WideD0507
public import WideD0508
public import WideD0509
public import WideD0510
public import WideD0511

/-! Credit 5. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide

noncomputable def full5 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then WideD0500.read (h/9) else WideD0501.read (h/9)) else (if (h%9) < 3 then WideD0502.read (h/9) else WideD0503.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then WideD0504.read (h/9) else WideD0505.read (h/9)) else (if (h%9) < 7 then WideD0506.read (h/9) else (if (h%9) < 8 then WideD0507.read (h/9) else WideD0508.read (h/9)))))
noncomputable def low5 (h : Nat) :=
  (if (h%3) < 1 then WideD0509.read (h/3) else (if (h%3) < 2 then WideD0510.read (h/3) else WideD0511.read (h/3)))
#print axioms full5
#print axioms low5
end CollatzLocal.Narrow.RangePlus.Wide
end
