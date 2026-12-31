module

public import RenewScale

/-! Checking the rescaled low residues at credit 7. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem group7at0 : Cover (check 7) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at9 : Cover (check 7) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at18 : Cover (check 7) 18 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at27 : Cover (check 7) 27 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at36 : Cover (check 7) 36 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at45 : Cover (check 7) 45 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at54 : Cover (check 7) 54 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at63 : Cover (check 7) 63 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at72 : Cover (check 7) 72 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at81 : Cover (check 7) 81 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at90 : Cover (check 7) 90 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at99 : Cover (check 7) 99 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at108 : Cover (check 7) 108 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at117 : Cover (check 7) 117 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at126 : Cover (check 7) 126 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at135 : Cover (check 7) 135 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at144 : Cover (check 7) 144 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at153 : Cover (check 7) 153 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at162 : Cover (check 7) 162 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at171 : Cover (check 7) 171 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at180 : Cover (check 7) 180 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at189 : Cover (check 7) 189 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at198 : Cover (check 7) 198 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at207 : Cover (check 7) 207 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at216 : Cover (check 7) 216 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at225 : Cover (check 7) 225 9 :=
  Cover.kernel (by decide +kernel)

private theorem group7at234 : Cover (check 7) 234 9 :=
  Cover.kernel (by decide +kernel)

theorem credit7 : Cover (check 7) 0 243 :=
  (Cover.append (Cover.append (Cover.append (Cover.append group7at0 (Cover.append group7at9 group7at18)) (Cover.append group7at27 (Cover.append group7at36 group7at45))) (Cover.append (Cover.append group7at54 (Cover.append group7at63 group7at72)) (Cover.append (Cover.append group7at81 group7at90) (Cover.append group7at99 group7at108)))) (Cover.append (Cover.append (Cover.append group7at117 (Cover.append group7at126 group7at135)) (Cover.append (Cover.append group7at144 group7at153) (Cover.append group7at162 group7at171))) (Cover.append (Cover.append group7at180 (Cover.append group7at189 group7at198)) (Cover.append (Cover.append group7at207 group7at216) (Cover.append group7at225 group7at234)))))

#print axioms credit7
end CollatzLocal.Narrow.Renew
end
