module

public import Level.Count.Comparison.ErrorPrice

/-!
# The remaining allowance for discarded mass through generation 76

For a binomial count D on n bits, use the exact coefficients below h
in the sum of the positive parts of h-D. The upper tail is its reflection.
The integer column b gives the allowance for the remaining losses per
parent clock, in units of 10⁻²⁰.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Active Finset

namespace ForecastExact

/-- Collect only the positive summands. The third parameter is the
current count and the fourth is its binomial coefficient. -/
def walk (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r+1, i, c => c * (r+1) + walk n r (i+1) (c * (n-i) / (i+1))

def excess (n h : ℕ) := 2 * walk n h 0 1

private theorem walk_sum {n h : ℕ} (hh : h ≤ n+1) :
    walk n h 0 1 = ∑ i ∈ range (n+1), n.choose i * (h-i) := by
  have aux (r i : ℕ) (hr : i+r = h) :
      (∑ j ∈ range i, n.choose j * (h-j)) + walk n r i (n.choose i) =
        ∑ j ∈ range h, n.choose j * (h-j) := by
    induction r generalizing i with
    | zero => rw [walk, add_zero, ← hr, Nat.add_zero]
    | succ r ih =>
      rw [walk, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i),
        ← add_assoc, show r+1 = h-i by omega, ← sum_range_succ]
      exact ih (i+1) (by omega)
  have he : walk n h 0 1 = ∑ j ∈ range h, n.choose j * (h-j) := by
    simpa using aux h 0 (by omega)
  rw [he]
  refine sum_subset (range_mono hh) fun i _ hi => ?_
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hi)), mul_zero]

private theorem shortfall_eq {h n : ℕ} (hh : h ≤ n+1) :
    shortfall h n = (excess n h : ℝ) / ((2^n : ℕ) : ℝ) := by
  rw [shortfall_formula, div_mul_eq_mul_div, excess, walk_sum hh]
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]

private theorem surplus_eq (h n : ℕ) :
    surplus h n = (excess n (n-h) : ℝ) / ((2^n : ℕ) : ℝ) := by
  rw [← shortfall_eq (by omega : n-h ≤ n+1), surplus_formula, shortfall_formula,
    ← sum_range_reflect (fun i => (n.choose i : ℝ) * ((i-h : ℕ) : ℝ)) (n+1)]
  refine congrArg (2 / (2 : ℝ)^n * ·) (sum_congr rfl fun i hi => ?_)
  have hi' := mem_range_succ_iff.mp hi
  rw [Nat.add_sub_cancel, Nat.choose_symm hi', show n-i-h = n-h-i by omega]

set_option linter.style.longLine false in
def b (j : ℕ) : ℕ := (0x56BC8E0E15C0000056BC8BA38550000056BC8E0C90A0000056BC8BA271E0000056BC8E0C3FE0000056BC8BA144D0000056BC8E0B3AF0000056BC8BA43540000056BC8E0B4B800000EB262A93BEE00000EB262CFEC8800000BC1E8CCD05600000EB262CFF91E00000BC1E8CCE57A00000BC1E8F3A8B200000BC1E8CCC1A200000BC1E8F3893F00000BC1E8CD03FC00000BC1E91A6FA9000008D16F17455500000BC1E94121C4000008D16F64E77E000008D16FB225C4000008D16F8BB8BB000008D16FD9808A000008D16FD9672A000008D170288B20000008D16FDBD2D0000008D1700B19F5000008D16FE83EAA000008D17038460B000005E0F626FA44000008D170F9B9AF000005E0F6EBA320000005E0F81D524D000005E0F80EE8CC000005E0F93D1C06000005E0F9534C69000005E0FA57907F000005E0FA47A76C000005E0FB4D32E5000005E0FB5E24C4000005E0FCA96374000005E0FCBF0FC4000005E1133071DB000005E134BC10B9000005E5B2556A0C000607E799E6E8EE0006631023E93B510006B99FD3338C6A00074773D25BDD3300079DB4FAB01BD50008DF4D96D4F1AA0004D21DCDB0D67600057DD4C2128CB50005F0BC7934505600075607D1CCF2FB00083CEC9D2642BB0009A7434782D89A000AAB424DC622B6000E098AB25EC5AD001086185A4FD7F00013C0EC5D1B240B0016A3BBAC50E3FF001F1F29354E61A500257285DAEB849D002EB09050E0CF7F00370F5AEC7AEE5C004B86FB0C1E7E6F005AD191989C6F090070BA2B8EEEE386008247B6904F251900ABB5D7303090DD00D10946857E8A97010194756B0CB3140126D93115BB1FD901794F2CAA2A5C81 >>> (64*j)) % 18446744073709551616

def pay (j x p y q : ℕ) : Prop :=
  376 * ((lo j + hi j + 1) * b j * (p*q) + 100000000000000000000 * (x*q+y*p)) ≤
    1000 * ForecastLedger.f j * 100000000 * (p*q)

instance (j x p y q : ℕ) : Decidable (pay j x p y q) := by unfold pay; infer_instance

def test (j : ℕ) : Bool :=
  if look j = 1 + look (j+1) then decide (pay j 0 1 0 1) else
  let k := j + look j + 1
  let h := d k - d j
  let r := lateEdge k - lateEdge j
  let l := earlyEdge k - earlyEdge j
  decide (h ≤ r+1 ∧ pay j (excess r h) (2^r) (excess l (l-h)) (2^l))

def scan (a : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => test (a + j) && scan a j

private theorem of_scan {a n j : ℕ} (h : scan a n = true)
    (hl : a ≤ j) (hj : j < a + n) : test j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (show j ≤ a + n by omega) with rfl | lt
    · exact h.1
    · exact ih h.2 lt

section
set_option maxRecDepth 8192
-- Each block checks at most five exact pairs of binomial sums.
set_option maxHeartbeats 4000000

private theorem rows0 : scan 0 5 = true := by decide +kernel
private theorem rows5 : scan 5 5 = true := by decide +kernel
private theorem rows10 : scan 10 5 = true := by decide +kernel
private theorem rows15 : scan 15 5 = true := by decide +kernel
private theorem rows20 : scan 20 4 = true := by decide +kernel
private theorem rows24 : scan 24 4 = true := by decide +kernel
private theorem rows28 : scan 28 5 = true := by decide +kernel
private theorem rows33 : scan 33 5 = true := by decide +kernel
private theorem rows38 : scan 38 5 = true := by decide +kernel
private theorem rows43 : scan 43 5 = true := by decide +kernel
private theorem rows48 : scan 48 4 = true := by decide +kernel
private theorem rows52 : scan 52 4 = true := by decide +kernel
private theorem rows56 : scan 56 4 = true := by decide +kernel
private theorem rows60 : scan 60 3 = true := by decide +kernel
private theorem rows63 : scan 63 3 = true := by decide +kernel
private theorem rows66 : scan 66 3 = true := by decide +kernel
private theorem rows69 : scan 69 2 = true := by decide +kernel
private theorem rows71 : scan 71 2 = true := by decide +kernel
private theorem rows73 : scan 73 2 = true := by decide +kernel
private theorem rows75 : scan 75 2 = true := by decide +kernel

end

theorem checked {j : ℕ} (hj : j < 77) : test j = true := by
  have hlo := Nat.zero_le j
  rcases lt_or_ge j 5 with hu | hlo'
  · exact of_scan rows0 hlo hu
  have hlo'' := hlo'
  rcases lt_or_ge j 10 with hu | hlo'
  · exact of_scan rows5 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 15 with hu | hlo'
  · exact of_scan rows10 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 20 with hu | hlo'
  · exact of_scan rows15 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 24 with hu | hlo'
  · exact of_scan rows20 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 28 with hu | hlo'
  · exact of_scan rows24 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 33 with hu | hlo'
  · exact of_scan rows28 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 38 with hu | hlo'
  · exact of_scan rows33 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 43 with hu | hlo'
  · exact of_scan rows38 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 48 with hu | hlo'
  · exact of_scan rows43 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 52 with hu | hlo'
  · exact of_scan rows48 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 56 with hu | hlo'
  · exact of_scan rows52 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 60 with hu | hlo'
  · exact of_scan rows56 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 63 with hu | hlo'
  · exact of_scan rows60 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 66 with hu | hlo'
  · exact of_scan rows63 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 69 with hu | hlo'
  · exact of_scan rows66 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 71 with hu | hlo'
  · exact of_scan rows69 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 73 with hu | hlo'
  · exact of_scan rows71 hlo'' hu
  have hlo'' := hlo'
  rcases lt_or_ge j 75 with hu | hlo'
  · exact of_scan rows73 hlo'' hu
  have hlo'' := hlo'
  exact of_scan rows75 hlo'' hj

private theorem combined {j x p y q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : pay j x p y q) :
    0.376 * ((lo j + hi j + 1 : ℕ) : ℝ) * (b j / (100000000000000000000 : ℝ)) +
      0.376 * ((x : ℝ)/p + (y : ℝ)/q) ≤ forecastF j := by
  unfold pay at h
  have hh : (376 : ℝ) * (((lo j + hi j + 1 : ℕ) : ℝ) * b j * ((p : ℝ)*q) +
      100000000000000000000 * ((x : ℝ)*q+(y : ℝ)*p)) ≤
      1000 * ForecastLedger.f j * 100000000 * ((p : ℝ)*q) := by exact_mod_cast h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold forecastF
  field_simp
  linarith only [hh]

theorem price {j : ℕ} (hj : j < 77) :
    0.376 * (window j).card * (b j / (100000000000000000000 : ℝ)) + endpointCost j ≤
      forecastF j := by
  have h := checked hj
  unfold test at h
  rw [card_window (by omega), endpointCost]
  split_ifs with hq
  · rw [ite_eq_left hq, decide_eq_true_eq] at h
    simpa using combined (by decide) (by decide) h
  · rw [ite_eq_right hq] at h
    simp only [decide_eq_true_eq] at h
    rw [endpointFee, shortfall_eq h.1, surplus_eq]
    exact combined (by positivity) (by positivity) h.2

end ForecastExact

theorem forecast_endpoint_early {j : ℕ} (hj : j < 77) :
    0.376 * (window j).card * (ForecastExact.b j / (100000000000000000000 : ℝ)) +
      endpointCost j ≤ forecastF j :=
  ForecastExact.price hj

end CollatzLocal.Narrow
end
