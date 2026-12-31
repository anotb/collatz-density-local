module
public import WideD0400
public import WideD0401
public import WideD0402
public import WideD0403
public import WideD0404
public import WideD0405
public import WideD0406
public import WideD0407
public import WideD0408
public import WideD0409
public import WideD0410
public import WideD0411

/-! Credit 4. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide

noncomputable def full4 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then WideD0400.read (h/9) else WideD0401.read (h/9)) else (if (h%9) < 3 then WideD0402.read (h/9) else WideD0403.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then WideD0404.read (h/9) else WideD0405.read (h/9)) else (if (h%9) < 7 then WideD0406.read (h/9) else (if (h%9) < 8 then WideD0407.read (h/9) else WideD0408.read (h/9)))))
noncomputable def low4 (h : Nat) :=
  (if (h%3) < 1 then WideD0409.read (h/3) else (if (h%3) < 2 then WideD0410.read (h/3) else WideD0411.read (h/3)))
#print axioms full4
#print axioms low4
end CollatzLocal.Narrow.RangePlus.Wide
end
