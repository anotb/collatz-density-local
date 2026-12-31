module
public import WideD0300
public import WideD0301
public import WideD0302
public import WideD0303
public import WideD0304
public import WideD0305
public import WideD0306
public import WideD0307
public import WideD0308
public import WideD0309
public import WideD0310
public import WideD0311

/-! Credit 3. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide

noncomputable def full3 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then WideD0300.read (h/9) else WideD0301.read (h/9)) else (if (h%9) < 3 then WideD0302.read (h/9) else WideD0303.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then WideD0304.read (h/9) else WideD0305.read (h/9)) else (if (h%9) < 7 then WideD0306.read (h/9) else (if (h%9) < 8 then WideD0307.read (h/9) else WideD0308.read (h/9)))))
noncomputable def low3 (h : Nat) :=
  (if (h%3) < 1 then WideD0309.read (h/3) else (if (h%3) < 2 then WideD0310.read (h/3) else WideD0311.read (h/3)))
#print axioms full3
#print axioms low3
end CollatzLocal.Narrow.RangePlus.Wide
end
