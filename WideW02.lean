module
public import WideD0200
public import WideD0201
public import WideD0202
public import WideD0203
public import WideD0204
public import WideD0205
public import WideD0206
public import WideD0207
public import WideD0208
public import WideD0209
public import WideD0210
public import WideD0211

/-! Credit 2. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide

noncomputable def full2 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then WideD0200.read (h/9) else WideD0201.read (h/9)) else (if (h%9) < 3 then WideD0202.read (h/9) else WideD0203.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then WideD0204.read (h/9) else WideD0205.read (h/9)) else (if (h%9) < 7 then WideD0206.read (h/9) else (if (h%9) < 8 then WideD0207.read (h/9) else WideD0208.read (h/9)))))
noncomputable def low2 (h : Nat) :=
  (if (h%3) < 1 then WideD0209.read (h/3) else (if (h%3) < 2 then WideD0210.read (h/3) else WideD0211.read (h/3)))
#print axioms full2
#print axioms low2
end CollatzLocal.Narrow.RangePlus.Wide
end
