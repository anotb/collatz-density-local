module

public import RenewScale

/-! Checking the rescaled low residues at credit 10. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group10at0 : Cover (check 10) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at9 : Cover (check 10) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at18 : Cover (check 10) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at27 : Cover (check 10) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at36 : Cover (check 10) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at45 : Cover (check 10) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at54 : Cover (check 10) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at63 : Cover (check 10) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at72 : Cover (check 10) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at81 : Cover (check 10) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at90 : Cover (check 10) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at99 : Cover (check 10) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at108 : Cover (check 10) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at117 : Cover (check 10) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at126 : Cover (check 10) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at135 : Cover (check 10) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at144 : Cover (check 10) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at153 : Cover (check 10) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at162 : Cover (check 10) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at171 : Cover (check 10) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at180 : Cover (check 10) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at189 : Cover (check 10) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at198 : Cover (check 10) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at207 : Cover (check 10) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at216 : Cover (check 10) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at225 : Cover (check 10) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group10at234 : Cover (check 10) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit10 : Cover (check 10) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group10at0 (Cover.append group10at9 group10at18)) (Cover.append group10at27 (Cover.append group10at36 group10at45))) (Cover.append (Cover.append group10at54 (Cover.append group10at63 group10at72)) (Cover.append (Cover.append group10at81 group10at90) (Cover.append group10at99 group10at108)))) (Cover.append (Cover.append (Cover.append group10at117 (Cover.append group10at126 group10at135)) (Cover.append (Cover.append group10at144 group10at153) (Cover.append group10at162 group10at171))) (Cover.append (Cover.append group10at180 (Cover.append group10at189 group10at198)) (Cover.append (Cover.append group10at207 group10at216) (Cover.append group10at225 group10at234)))))

#print axioms credit10
end CollatzLocal.Narrow.Renew
end
