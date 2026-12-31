module
public import WideD0800
public import WideD0801
public import WideD0802
public import WideD0803
public import WideD0804
public import WideD0805
public import WideD0806
public import WideD0807
public import WideD0808
public import WideD0809
public import WideD0810
public import WideD0811

/-! Credit 8. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide

noncomputable def full8 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then WideD0800.read (h/9) else WideD0801.read (h/9)) else (if (h%9) < 3 then WideD0802.read (h/9) else WideD0803.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then WideD0804.read (h/9) else WideD0805.read (h/9)) else (if (h%9) < 7 then WideD0806.read (h/9) else (if (h%9) < 8 then WideD0807.read (h/9) else WideD0808.read (h/9)))))
noncomputable def low8 (h : Nat) :=
  (if (h%3) < 1 then WideD0809.read (h/3) else (if (h%3) < 2 then WideD0810.read (h/3) else WideD0811.read (h/3)))
#print axioms full8
#print axioms low8
end CollatzLocal.Narrow.RangePlus.Wide
end
