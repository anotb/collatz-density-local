module
public import Init

/-! Integer witnesses for ordered changes of opening precision. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Prior

/-- A code names a rank, a length, and then boxes containing a depth,
tolerance and lower deficit in multiples of 256. -/
def rk (a : Nat) := a % 32
def len (a : Nat) := (a >>> 5) % 32
def box (a i : Nat) := a >>> (10 + 28*i)
def depth (a i : Nat) := 300 + 20 * (box a i % 4)
def width (a i : Nat) := (box a i >>> 2) % 16384
def expo (a i : Nat) := (box a i >>> 16) % 4096
def delta (a i : Nat) := width a (i+1) - width a i
def price (U : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => width a 0 * 274877906944
  | i+1 => price U a i + delta a i * U (expo a i)
def okSteps (a : Nat) : Nat → Bool
  | 0 => true
  | i+1 => decide (depth a i ≤ depth a (i+1)) &&
    decide (width a i ≤ width a (i+1)) && okSteps a i
def ok (U : Nat → Nat) (a k d : Nat) : Bool :=
  decide (rk a ≤ k) && decide (width a (len a) = 8192) &&
  decide (d = 256 * (d/256)) && okSteps a (len a) &&
  decide (price U a (len a) ^ 256 * 2^(d/256) ≤ 2^13056)
def testU (U : Nat → Nat) (e : Nat) : Bool :=
  decide (2^9728 ≤ U e ^ 256 * 2^e)

def scan (f : Nat → Bool) (base : Nat) : Nat → Bool
  | 0 => true
  | i+1 => f (base+i) && scan f base i

theorem scan_at {f : Nat → Bool} {a n i : Nat} (h : scan f a n = true)
    (lo : a ≤ i) (hi : i < a+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    by_cases e : i = a + n
    · rw [e]; exact h.1
    exact ih h.2 (by omega)

theorem steps_at {a n i : Nat} (h : okSteps a n = true) (hi : i < n) :
    depth a i ≤ depth a (i+1) ∧ width a i ≤ width a (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [okSteps,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : i = n
    · rw [e]; exact h.1
    exact ih h.2 (by omega)

theorem depth_mono {a n : Nat} (h : okSteps a n = true)
    {i j : Nat} (ij : i ≤ j) (jn : j ≤ n) : depth a i ≤ depth a j := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    exact e ▸ Nat.le_refl (depth a 0)
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (steps_at h (by omega : j < n)).1

theorem depth_range (a i : Nat) : 37 ≤ depth a i ∧ depth a i ≤ 1560 := by
  unfold depth
  omega

theorem expo_range (a i : Nat) : expo a i < 4096 :=
  Nat.mod_lt _ (by decide)

theorem extract {U : Nat → Nat} {a k d : Nat} (h : ok U a k d = true) :
    rk a ≤ k ∧ width a (len a) = 8192 ∧ d = 256 * (d/256) ∧
      okSteps a (len a) = true ∧ price U a (len a) ^ 256 * 2^(d/256) ≤ 2^13056 := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

#print axioms scan_at
#print axioms steps_at
#print axioms depth_mono
#print axioms depth_range
#print axioms expo_range
#print axioms extract

end CollatzLocal.Narrow.DensityRoute.Port.Prior
end
