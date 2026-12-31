module

public import RenewScale

/-! Checking the rescaled low residues at credit 4. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group4at0 : Cover (check 4) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at9 : Cover (check 4) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at18 : Cover (check 4) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at27 : Cover (check 4) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at36 : Cover (check 4) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at45 : Cover (check 4) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at54 : Cover (check 4) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at63 : Cover (check 4) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at72 : Cover (check 4) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at81 : Cover (check 4) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at90 : Cover (check 4) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at99 : Cover (check 4) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at108 : Cover (check 4) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at117 : Cover (check 4) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at126 : Cover (check 4) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at135 : Cover (check 4) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at144 : Cover (check 4) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at153 : Cover (check 4) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at162 : Cover (check 4) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at171 : Cover (check 4) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at180 : Cover (check 4) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at189 : Cover (check 4) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at198 : Cover (check 4) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at207 : Cover (check 4) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at216 : Cover (check 4) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at225 : Cover (check 4) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group4at234 : Cover (check 4) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit4 : Cover (check 4) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group4at0 (Cover.append group4at9 group4at18)) (Cover.append group4at27 (Cover.append group4at36 group4at45))) (Cover.append (Cover.append group4at54 (Cover.append group4at63 group4at72)) (Cover.append (Cover.append group4at81 group4at90) (Cover.append group4at99 group4at108)))) (Cover.append (Cover.append (Cover.append group4at117 (Cover.append group4at126 group4at135)) (Cover.append (Cover.append group4at144 group4at153) (Cover.append group4at162 group4at171))) (Cover.append (Cover.append group4at180 (Cover.append group4at189 group4at198)) (Cover.append (Cover.append group4at207 group4at216) (Cover.append group4at225 group4at234)))))

#print axioms credit4
end CollatzLocal.Narrow.Renew
end
