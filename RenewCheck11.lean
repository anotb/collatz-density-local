module

public import RenewScale

/-! Checking the rescaled low residues at credit 11. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group11at0 : Cover (check 11) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at9 : Cover (check 11) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at18 : Cover (check 11) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at27 : Cover (check 11) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at36 : Cover (check 11) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at45 : Cover (check 11) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at54 : Cover (check 11) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at63 : Cover (check 11) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at72 : Cover (check 11) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at81 : Cover (check 11) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at90 : Cover (check 11) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at99 : Cover (check 11) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at108 : Cover (check 11) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at117 : Cover (check 11) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at126 : Cover (check 11) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at135 : Cover (check 11) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at144 : Cover (check 11) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at153 : Cover (check 11) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at162 : Cover (check 11) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at171 : Cover (check 11) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at180 : Cover (check 11) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at189 : Cover (check 11) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at198 : Cover (check 11) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at207 : Cover (check 11) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at216 : Cover (check 11) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at225 : Cover (check 11) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group11at234 : Cover (check 11) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit11 : Cover (check 11) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group11at0 (Cover.append group11at9 group11at18)) (Cover.append group11at27 (Cover.append group11at36 group11at45))) (Cover.append (Cover.append group11at54 (Cover.append group11at63 group11at72)) (Cover.append (Cover.append group11at81 group11at90) (Cover.append group11at99 group11at108)))) (Cover.append (Cover.append (Cover.append group11at117 (Cover.append group11at126 group11at135)) (Cover.append (Cover.append group11at144 group11at153) (Cover.append group11at162 group11at171))) (Cover.append (Cover.append group11at180 (Cover.append group11at189 group11at198)) (Cover.append (Cover.append group11at207 group11at216) (Cover.append group11at225 group11at234)))))

#print axioms credit11
end CollatzLocal.Narrow.Renew
end
