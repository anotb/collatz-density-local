module

public import RenewScale

/-! Checking the rescaled low residues at credit 5. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group5at0 : Cover (check 5) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at9 : Cover (check 5) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at18 : Cover (check 5) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at27 : Cover (check 5) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at36 : Cover (check 5) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at45 : Cover (check 5) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at54 : Cover (check 5) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at63 : Cover (check 5) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at72 : Cover (check 5) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at81 : Cover (check 5) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at90 : Cover (check 5) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at99 : Cover (check 5) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at108 : Cover (check 5) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at117 : Cover (check 5) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at126 : Cover (check 5) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at135 : Cover (check 5) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at144 : Cover (check 5) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at153 : Cover (check 5) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at162 : Cover (check 5) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at171 : Cover (check 5) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at180 : Cover (check 5) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at189 : Cover (check 5) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at198 : Cover (check 5) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at207 : Cover (check 5) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at216 : Cover (check 5) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at225 : Cover (check 5) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group5at234 : Cover (check 5) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit5 : Cover (check 5) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group5at0 (Cover.append group5at9 group5at18)) (Cover.append group5at27 (Cover.append group5at36 group5at45))) (Cover.append (Cover.append group5at54 (Cover.append group5at63 group5at72)) (Cover.append (Cover.append group5at81 group5at90) (Cover.append group5at99 group5at108)))) (Cover.append (Cover.append (Cover.append group5at117 (Cover.append group5at126 group5at135)) (Cover.append (Cover.append group5at144 group5at153) (Cover.append group5at162 group5at171))) (Cover.append (Cover.append group5at180 (Cover.append group5at189 group5at198)) (Cover.append (Cover.append group5at207 group5at216) (Cover.append group5at225 group5at234)))))

#print axioms credit5
end CollatzLocal.Narrow.Renew
end
