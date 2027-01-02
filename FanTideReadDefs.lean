module
public import FanTideMask
public import FanDigit

/-! The forward one-letter law is evaluated at the destination of each inverse edge.
Only full ranks leaving fewer than five trits use the uniform decoder. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Read

def chi (y : ℕ) : ℝ := 1 - 2 * maskH y / maskW y

def B (y : ℕ) (e : Bool) : ℝ := Look.sg e * chi (move y e)

def signedBias (A : Finset ℕ) (r : ℕ → ℕ) (x i : ℕ) : ℝ :=
  Look.sg (digit (r x) i) * Forecast.bias A r i (r x % 2^i)

def den (A : Finset ℕ) (r : ℕ → ℕ) (x i : ℕ) : ℕ → List Bool → ℝ
  | _, [] => 1
  | y, e::w => (1 + B y e * signedBias A r x (i+w.length)) *
      den A r x i (move y e) w

def decode (l t : ℕ) (A : Finset ℕ) (a : Item) : ℝ :=
  if rank a.2 + 5 ≤ l then
    (2:ℝ)^t / A.card * edgeProduct maskP a.1 a.2 /
      den A (code l t) a.1 0 a.1 a.2
  else 1 / 2^t

theorem decode_eq {l t : ℕ} (A : Finset ℕ) {a : Item} (hk : rank a.2 + 5 ≤ l) :
    decode l t A a = (2:ℝ)^t / A.card * edgeProduct maskP a.1 a.2 /
      den A (code l t) a.1 0 a.1 a.2 := by
  rw [decode,ite_eq_left hk]

theorem decode_high {l t : ℕ} (A : Finset ℕ) {a : Item} (hk : ¬ rank a.2 + 5 ≤ l) :
    decode l t A a = 1 / 2^t := by
  rw [decode,ite_eq_right hk]

#print axioms decode_eq
#print axioms decode_high
end CollatzLocal.TritCube.Path.Fan.Tide.Read
end
end
