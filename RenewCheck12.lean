module

public import RenewScale

/-! Checking the rescaled low residues at credit 12. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group12at0 : Cover (check 12) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at9 : Cover (check 12) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at18 : Cover (check 12) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at27 : Cover (check 12) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at36 : Cover (check 12) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at45 : Cover (check 12) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at54 : Cover (check 12) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at63 : Cover (check 12) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at72 : Cover (check 12) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at81 : Cover (check 12) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at90 : Cover (check 12) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at99 : Cover (check 12) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at108 : Cover (check 12) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at117 : Cover (check 12) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at126 : Cover (check 12) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at135 : Cover (check 12) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at144 : Cover (check 12) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at153 : Cover (check 12) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at162 : Cover (check 12) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at171 : Cover (check 12) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at180 : Cover (check 12) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at189 : Cover (check 12) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at198 : Cover (check 12) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at207 : Cover (check 12) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at216 : Cover (check 12) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at225 : Cover (check 12) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group12at234 : Cover (check 12) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit12 : Cover (check 12) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group12at0 (Cover.append group12at9 group12at18)) (Cover.append group12at27 (Cover.append group12at36 group12at45))) (Cover.append (Cover.append group12at54 (Cover.append group12at63 group12at72)) (Cover.append (Cover.append group12at81 group12at90) (Cover.append group12at99 group12at108)))) (Cover.append (Cover.append (Cover.append group12at117 (Cover.append group12at126 group12at135)) (Cover.append (Cover.append group12at144 group12at153) (Cover.append group12at162 group12at171))) (Cover.append (Cover.append group12at180 (Cover.append group12at189 group12at198)) (Cover.append (Cover.append group12at207 group12at216) (Cover.append group12at225 group12at234)))))

#print axioms credit12
end CollatzLocal.Narrow.Renew
end
