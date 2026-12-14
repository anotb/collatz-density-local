module

public import Level.Count.Data.NativeData
public import Level.Count.Forecast.NativeReceipt
public import Level.Count.Forecast.NativeSeeds

/-! Every charged prefix, the two endpoint records, and the final sum. -/

@[expose] public section
namespace CollatzLocal.Narrow.NativeSeed
open NativeGrid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- A block contains 64 binary masks, each with 41 prescribed ones.
private theorem section0 : CheckedReceipts chosen tape 0 64 :=
  receipts_spec chosen tape 0 64 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- A block contains 64 binary masks, each with 41 prescribed ones.
private theorem section1 : CheckedReceipts chosen tape 64 128 :=
  receipts_spec chosen tape 64 64 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- A block contains 64 binary masks, each with 41 prescribed ones.
private theorem section2 : CheckedReceipts chosen tape 128 192 :=
  receipts_spec chosen tape 128 64 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- A block contains 64 binary masks, each with 41 prescribed ones.
private theorem section3 : CheckedReceipts chosen tape 192 256 :=
  receipts_spec chosen tape 192 64 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- A block contains 64 binary masks, each with 41 prescribed ones.
private theorem section4 : CheckedReceipts chosen tape 256 320 :=
  receipts_spec chosen tape 256 64 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- A block contains 64 binary masks, each with 41 prescribed ones.
private theorem section5 : CheckedReceipts chosen tape 320 384 :=
  receipts_spec chosen tape 320 64 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- A block contains 64 binary masks, each with 41 prescribed ones.
private theorem section6 : CheckedReceipts chosen tape 384 448 :=
  receipts_spec chosen tape 384 64 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- A block contains 64 binary masks, each with 41 prescribed ones.
private theorem section7 : CheckedReceipts chosen tape 448 512 :=
  receipts_spec chosen tape 448 64 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- A block contains 64 binary masks, each with 41 prescribed ones.
private theorem section8 : CheckedReceipts chosen tape 512 576 :=
  receipts_spec chosen tape 512 64 (by decide +kernel)

theorem chosen_paid : CheckedReceipts chosen tape 0 total :=
  (CheckedReceipts.join (CheckedReceipts.join (CheckedReceipts.join section0
    section1)
    (CheckedReceipts.join section2
    section3))
    (CheckedReceipts.join (CheckedReceipts.join section4
    section5)
    (CheckedReceipts.join section6
    (CheckedReceipts.join section7
    section8))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
-- Sum the integer credits in the same prefix records.
theorem chosen_total : tally chosen total = 8232023294 := by decide +kernel

theorem chosen_value : 8200000000 ≤ tally chosen total := by rw [chosen_total]; decide

end CollatzLocal.Narrow.NativeSeed
end
