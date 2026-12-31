module

public import RenewScale

/-! Checking the rescaled low residues at credit 9. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group9at0 : Cover (check 9) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at9 : Cover (check 9) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at18 : Cover (check 9) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at27 : Cover (check 9) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at36 : Cover (check 9) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at45 : Cover (check 9) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at54 : Cover (check 9) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at63 : Cover (check 9) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at72 : Cover (check 9) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at81 : Cover (check 9) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at90 : Cover (check 9) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at99 : Cover (check 9) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at108 : Cover (check 9) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at117 : Cover (check 9) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at126 : Cover (check 9) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at135 : Cover (check 9) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at144 : Cover (check 9) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at153 : Cover (check 9) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at162 : Cover (check 9) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at171 : Cover (check 9) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at180 : Cover (check 9) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at189 : Cover (check 9) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at198 : Cover (check 9) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at207 : Cover (check 9) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at216 : Cover (check 9) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at225 : Cover (check 9) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group9at234 : Cover (check 9) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit9 : Cover (check 9) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group9at0 (Cover.append group9at9 group9at18)) (Cover.append group9at27 (Cover.append group9at36 group9at45))) (Cover.append (Cover.append group9at54 (Cover.append group9at63 group9at72)) (Cover.append (Cover.append group9at81 group9at90) (Cover.append group9at99 group9at108)))) (Cover.append (Cover.append (Cover.append group9at117 (Cover.append group9at126 group9at135)) (Cover.append (Cover.append group9at144 group9at153) (Cover.append group9at162 group9at171))) (Cover.append (Cover.append group9at180 (Cover.append group9at189 group9at198)) (Cover.append (Cover.append group9at207 group9at216) (Cover.append group9at225 group9at234)))))

#print axioms credit9
end CollatzLocal.Narrow.Renew
end
