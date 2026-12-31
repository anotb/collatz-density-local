module

public import RenewScale

/-! Checking the rescaled low residues at credit 3. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group3at0 : Cover (check 3) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at9 : Cover (check 3) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at18 : Cover (check 3) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at27 : Cover (check 3) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at36 : Cover (check 3) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at45 : Cover (check 3) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at54 : Cover (check 3) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at63 : Cover (check 3) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at72 : Cover (check 3) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at81 : Cover (check 3) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at90 : Cover (check 3) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at99 : Cover (check 3) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at108 : Cover (check 3) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at117 : Cover (check 3) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at126 : Cover (check 3) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at135 : Cover (check 3) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at144 : Cover (check 3) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at153 : Cover (check 3) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at162 : Cover (check 3) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at171 : Cover (check 3) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at180 : Cover (check 3) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at189 : Cover (check 3) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at198 : Cover (check 3) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at207 : Cover (check 3) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at216 : Cover (check 3) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at225 : Cover (check 3) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group3at234 : Cover (check 3) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit3 : Cover (check 3) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group3at0 (Cover.append group3at9 group3at18)) (Cover.append group3at27 (Cover.append group3at36 group3at45))) (Cover.append (Cover.append group3at54 (Cover.append group3at63 group3at72)) (Cover.append (Cover.append group3at81 group3at90) (Cover.append group3at99 group3at108)))) (Cover.append (Cover.append (Cover.append group3at117 (Cover.append group3at126 group3at135)) (Cover.append (Cover.append group3at144 group3at153) (Cover.append group3at162 group3at171))) (Cover.append (Cover.append group3at180 (Cover.append group3at189 group3at198)) (Cover.append (Cover.append group3at207 group3at216) (Cover.append group3at225 group3at234)))))

#print axioms credit3
end CollatzLocal.Narrow.Renew
end
