module

public import RenewScale

/-! Checking the rescaled low residues at credit 6. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group6at0 : Cover (check 6) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at9 : Cover (check 6) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at18 : Cover (check 6) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at27 : Cover (check 6) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at36 : Cover (check 6) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at45 : Cover (check 6) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at54 : Cover (check 6) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at63 : Cover (check 6) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at72 : Cover (check 6) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at81 : Cover (check 6) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at90 : Cover (check 6) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at99 : Cover (check 6) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at108 : Cover (check 6) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at117 : Cover (check 6) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at126 : Cover (check 6) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at135 : Cover (check 6) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at144 : Cover (check 6) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at153 : Cover (check 6) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at162 : Cover (check 6) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at171 : Cover (check 6) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at180 : Cover (check 6) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at189 : Cover (check 6) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at198 : Cover (check 6) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at207 : Cover (check 6) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at216 : Cover (check 6) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at225 : Cover (check 6) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group6at234 : Cover (check 6) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit6 : Cover (check 6) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group6at0 (Cover.append group6at9 group6at18)) (Cover.append group6at27 (Cover.append group6at36 group6at45))) (Cover.append (Cover.append group6at54 (Cover.append group6at63 group6at72)) (Cover.append (Cover.append group6at81 group6at90) (Cover.append group6at99 group6at108)))) (Cover.append (Cover.append (Cover.append group6at117 (Cover.append group6at126 group6at135)) (Cover.append (Cover.append group6at144 group6at153) (Cover.append group6at162 group6at171))) (Cover.append (Cover.append group6at180 (Cover.append group6at189 group6at198)) (Cover.append (Cover.append group6at207 group6at216) (Cover.append group6at225 group6at234)))))

#print axioms credit6
end CollatzLocal.Narrow.Renew
end
