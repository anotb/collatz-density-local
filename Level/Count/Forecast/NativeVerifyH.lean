module

public import Level.Count.Data.NativeData

/-! Independent 512-cell checks for the two static tilted profiles. -/

@[expose] public section
namespace CollatzLocal.Narrow.NativeGrid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH266 : Checked 136192 136704 :=
  checked_rows 136192 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH267 : Checked 136704 137216 :=
  checked_rows 136704 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH268 : Checked 137216 137728 :=
  checked_rows 137216 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH269 : Checked 137728 138240 :=
  checked_rows 137728 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH270 : Checked 138240 138752 :=
  checked_rows 138240 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH271 : Checked 138752 139264 :=
  checked_rows 138752 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH272 : Checked 139264 139776 :=
  checked_rows 139264 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH273 : Checked 139776 140288 :=
  checked_rows 139776 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH274 : Checked 140288 140800 :=
  checked_rows 140288 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH275 : Checked 140800 141312 :=
  checked_rows 140800 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH276 : Checked 141312 141824 :=
  checked_rows 141312 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH277 : Checked 141824 142336 :=
  checked_rows 141824 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH278 : Checked 142336 142848 :=
  checked_rows 142336 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH279 : Checked 142848 143360 :=
  checked_rows 142848 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH280 : Checked 143360 143872 :=
  checked_rows 143360 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH281 : Checked 143872 144384 :=
  checked_rows 143872 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH282 : Checked 144384 144896 :=
  checked_rows 144384 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH283 : Checked 144896 145408 :=
  checked_rows 144896 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH284 : Checked 145408 145920 :=
  checked_rows 145408 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH285 : Checked 145920 146432 :=
  checked_rows 145920 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH286 : Checked 146432 146944 :=
  checked_rows 146432 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH287 : Checked 146944 147456 :=
  checked_rows 146944 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH288 : Checked 147456 147968 :=
  checked_rows 147456 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH289 : Checked 147968 148480 :=
  checked_rows 147968 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH290 : Checked 148480 148992 :=
  checked_rows 148480 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH291 : Checked 148992 149504 :=
  checked_rows 148992 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH292 : Checked 149504 150016 :=
  checked_rows 149504 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH293 : Checked 150016 150528 :=
  checked_rows 150016 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH294 : Checked 150528 151040 :=
  checked_rows 150528 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH295 : Checked 151040 151552 :=
  checked_rows 151040 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH296 : Checked 151552 152064 :=
  checked_rows 151552 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH297 : Checked 152064 152576 :=
  checked_rows 152064 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH298 : Checked 152576 153088 :=
  checked_rows 152576 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH299 : Checked 153088 153600 :=
  checked_rows 153088 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH300 : Checked 153600 154112 :=
  checked_rows 153600 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH301 : Checked 154112 154624 :=
  checked_rows 154112 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH302 : Checked 154624 155136 :=
  checked_rows 154624 512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- The kernel checks 512 table records and their two affine images.
private theorem cellsH303 : Checked 155136 155648 :=
  checked_rows 155136 512 (by decide +kernel)

theorem partH : Checked 136192 155648 :=
  (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join cellsH266
    cellsH267)
    (Checked.join cellsH268
    cellsH269))
    (Checked.join (Checked.join cellsH270
    cellsH271)
    (Checked.join cellsH272
    (Checked.join cellsH273
    cellsH274))))
    (Checked.join (Checked.join (Checked.join cellsH275
    cellsH276)
    (Checked.join cellsH277
    (Checked.join cellsH278
    cellsH279)))
    (Checked.join (Checked.join cellsH280
    cellsH281)
    (Checked.join cellsH282
    (Checked.join cellsH283
    cellsH284)))))
    (Checked.join (Checked.join (Checked.join (Checked.join cellsH285
    cellsH286)
    (Checked.join cellsH287
    cellsH288))
    (Checked.join (Checked.join cellsH289
    cellsH290)
    (Checked.join cellsH291
    (Checked.join cellsH292
    cellsH293))))
    (Checked.join (Checked.join (Checked.join cellsH294
    cellsH295)
    (Checked.join cellsH296
    (Checked.join cellsH297
    cellsH298)))
    (Checked.join (Checked.join cellsH299
    cellsH300)
    (Checked.join cellsH301
    (Checked.join cellsH302
    cellsH303))))))

end CollatzLocal.Narrow.NativeGrid
end
