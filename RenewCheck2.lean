module

public import RenewScale

/-! Checking the rescaled low residues at credit 2. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group2at0 : Cover (check 2) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at9 : Cover (check 2) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at18 : Cover (check 2) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at27 : Cover (check 2) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at36 : Cover (check 2) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at45 : Cover (check 2) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at54 : Cover (check 2) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at63 : Cover (check 2) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at72 : Cover (check 2) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at81 : Cover (check 2) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at90 : Cover (check 2) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at99 : Cover (check 2) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at108 : Cover (check 2) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at117 : Cover (check 2) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at126 : Cover (check 2) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at135 : Cover (check 2) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at144 : Cover (check 2) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at153 : Cover (check 2) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at162 : Cover (check 2) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at171 : Cover (check 2) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at180 : Cover (check 2) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at189 : Cover (check 2) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at198 : Cover (check 2) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at207 : Cover (check 2) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at216 : Cover (check 2) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at225 : Cover (check 2) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group2at234 : Cover (check 2) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit2 : Cover (check 2) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group2at0 (Cover.append group2at9 group2at18)) (Cover.append group2at27 (Cover.append group2at36 group2at45))) (Cover.append (Cover.append group2at54 (Cover.append group2at63 group2at72)) (Cover.append (Cover.append group2at81 group2at90) (Cover.append group2at99 group2at108)))) (Cover.append (Cover.append (Cover.append group2at117 (Cover.append group2at126 group2at135)) (Cover.append (Cover.append group2at144 group2at153) (Cover.append group2at162 group2at171))) (Cover.append (Cover.append group2at180 (Cover.append group2at189 group2at198)) (Cover.append (Cover.append group2at207 group2at216) (Cover.append group2at225 group2at234)))))

#print axioms credit2
end CollatzLocal.Narrow.Renew
end
