module

public import RenewScale

/-! Checking the rescaled low residues at credit 8. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group8at0 : Cover (check 8) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at9 : Cover (check 8) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at18 : Cover (check 8) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at27 : Cover (check 8) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at36 : Cover (check 8) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at45 : Cover (check 8) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at54 : Cover (check 8) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at63 : Cover (check 8) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at72 : Cover (check 8) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at81 : Cover (check 8) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at90 : Cover (check 8) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at99 : Cover (check 8) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at108 : Cover (check 8) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at117 : Cover (check 8) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at126 : Cover (check 8) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at135 : Cover (check 8) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at144 : Cover (check 8) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at153 : Cover (check 8) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at162 : Cover (check 8) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at171 : Cover (check 8) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at180 : Cover (check 8) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at189 : Cover (check 8) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at198 : Cover (check 8) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at207 : Cover (check 8) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at216 : Cover (check 8) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at225 : Cover (check 8) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group8at234 : Cover (check 8) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit8 : Cover (check 8) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group8at0 (Cover.append group8at9 group8at18)) (Cover.append group8at27 (Cover.append group8at36 group8at45))) (Cover.append (Cover.append group8at54 (Cover.append group8at63 group8at72)) (Cover.append (Cover.append group8at81 group8at90) (Cover.append group8at99 group8at108)))) (Cover.append (Cover.append (Cover.append group8at117 (Cover.append group8at126 group8at135)) (Cover.append (Cover.append group8at144 group8at153) (Cover.append group8at162 group8at171))) (Cover.append (Cover.append group8at180 (Cover.append group8at189 group8at198)) (Cover.append (Cover.append group8at207 group8at216) (Cover.append group8at225 group8at234)))))

#print axioms credit8
end CollatzLocal.Narrow.Renew
end
