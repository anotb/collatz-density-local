module

public import RenewScale

/-! Checking the rescaled low residues at credit 13. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group13at0 : Cover (check 13) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at9 : Cover (check 13) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at18 : Cover (check 13) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at27 : Cover (check 13) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at36 : Cover (check 13) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at45 : Cover (check 13) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at54 : Cover (check 13) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at63 : Cover (check 13) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at72 : Cover (check 13) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at81 : Cover (check 13) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at90 : Cover (check 13) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at99 : Cover (check 13) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at108 : Cover (check 13) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at117 : Cover (check 13) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at126 : Cover (check 13) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at135 : Cover (check 13) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at144 : Cover (check 13) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at153 : Cover (check 13) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at162 : Cover (check 13) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at171 : Cover (check 13) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at180 : Cover (check 13) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at189 : Cover (check 13) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at198 : Cover (check 13) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at207 : Cover (check 13) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at216 : Cover (check 13) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at225 : Cover (check 13) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group13at234 : Cover (check 13) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit13 : Cover (check 13) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group13at0 (Cover.append group13at9 group13at18)) (Cover.append group13at27 (Cover.append group13at36 group13at45))) (Cover.append (Cover.append group13at54 (Cover.append group13at63 group13at72)) (Cover.append (Cover.append group13at81 group13at90) (Cover.append group13at99 group13at108)))) (Cover.append (Cover.append (Cover.append group13at117 (Cover.append group13at126 group13at135)) (Cover.append (Cover.append group13at144 group13at153) (Cover.append group13at162 group13at171))) (Cover.append (Cover.append group13at180 (Cover.append group13at189 group13at198)) (Cover.append (Cover.append group13at207 group13at216) (Cover.append group13at225 group13at234)))))

#print axioms credit13
end CollatzLocal.Narrow.Renew
end
