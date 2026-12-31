module

public import RenewScale

/-! Checking the rescaled low residues at credit 0. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group0at0 : Cover (check 0) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at9 : Cover (check 0) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at18 : Cover (check 0) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at27 : Cover (check 0) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at36 : Cover (check 0) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at45 : Cover (check 0) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at54 : Cover (check 0) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at63 : Cover (check 0) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at72 : Cover (check 0) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at81 : Cover (check 0) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at90 : Cover (check 0) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at99 : Cover (check 0) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at108 : Cover (check 0) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at117 : Cover (check 0) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at126 : Cover (check 0) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at135 : Cover (check 0) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at144 : Cover (check 0) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at153 : Cover (check 0) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at162 : Cover (check 0) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at171 : Cover (check 0) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at180 : Cover (check 0) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at189 : Cover (check 0) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at198 : Cover (check 0) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at207 : Cover (check 0) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at216 : Cover (check 0) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at225 : Cover (check 0) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group0at234 : Cover (check 0) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit0 : Cover (check 0) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group0at0 (Cover.append group0at9 group0at18)) (Cover.append group0at27 (Cover.append group0at36 group0at45))) (Cover.append (Cover.append group0at54 (Cover.append group0at63 group0at72)) (Cover.append (Cover.append group0at81 group0at90) (Cover.append group0at99 group0at108)))) (Cover.append (Cover.append (Cover.append group0at117 (Cover.append group0at126 group0at135)) (Cover.append (Cover.append group0at144 group0at153) (Cover.append group0at162 group0at171))) (Cover.append (Cover.append group0at180 (Cover.append group0at189 group0at198)) (Cover.append (Cover.append group0at207 group0at216) (Cover.append group0at225 group0at234)))))

#print axioms credit0
end CollatzLocal.Narrow.Renew
end
