module

public import Level.Count.Forecast.NativeGrid
public import Level.Count.Data.NativeDataA
public import Level.Count.Data.NativeDataB

/-!
# Packed native grid

Each packet contains 128 records of 432 bits each. Record 194560
is the right endpoint with the three final integral totals.
-/

@[expose] public section
namespace CollatzLocal.Narrow.NativeGrid

def packet (k : ℕ) : ℕ := if k < 768 then packetA k else packetB k

def tape (i : ℕ) : ℕ :=
  (packet (i / 128) >>> (432 * (i % 128))) % 2 ^ 432

def Checked (l r : ℕ) : Prop := ∀ j, l ≤ j → j < r → cell tape j = true

theorem Checked.join {l m r : ℕ} (left : Checked l m) (right : Checked m r) : Checked l r := by
  intro j hj hr
  rcases lt_or_ge j m with h | h
  · exact left j hj h
  · exact right j h hr

theorem checked_rows (l n : ℕ) (h : rows tape l n = true) : Checked l (l+n) := rows_spec h

theorem checked_ends : ends tape = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- Check the first 512 records and both affine images.
theorem checked_start : Checked 0 512 :=
  checked_rows 0 512 (by decide +kernel)

end CollatzLocal.Narrow.NativeGrid
end
