module

public import RenewScale

/-! Checking the rescaled low residues at credit 1. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group1at0 : Cover (check 1) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at9 : Cover (check 1) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at18 : Cover (check 1) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at27 : Cover (check 1) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at36 : Cover (check 1) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at45 : Cover (check 1) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at54 : Cover (check 1) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at63 : Cover (check 1) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at72 : Cover (check 1) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at81 : Cover (check 1) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at90 : Cover (check 1) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at99 : Cover (check 1) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at108 : Cover (check 1) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at117 : Cover (check 1) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at126 : Cover (check 1) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at135 : Cover (check 1) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at144 : Cover (check 1) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at153 : Cover (check 1) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at162 : Cover (check 1) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at171 : Cover (check 1) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at180 : Cover (check 1) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at189 : Cover (check 1) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at198 : Cover (check 1) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at207 : Cover (check 1) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at216 : Cover (check 1) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at225 : Cover (check 1) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group1at234 : Cover (check 1) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit1 : Cover (check 1) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group1at0 (Cover.append group1at9 group1at18)) (Cover.append group1at27 (Cover.append group1at36 group1at45))) (Cover.append (Cover.append group1at54 (Cover.append group1at63 group1at72)) (Cover.append (Cover.append group1at81 group1at90) (Cover.append group1at99 group1at108)))) (Cover.append (Cover.append (Cover.append group1at117 (Cover.append group1at126 group1at135)) (Cover.append (Cover.append group1at144 group1at153) (Cover.append group1at162 group1at171))) (Cover.append (Cover.append group1at180 (Cover.append group1at189 group1at198)) (Cover.append (Cover.append group1at207 group1at216) (Cover.append group1at225 group1at234)))))

#print axioms credit1
end CollatzLocal.Narrow.Renew
end
