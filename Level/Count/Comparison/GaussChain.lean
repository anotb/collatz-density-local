module

public import Level.Count.Comparison.GaussGridExp
public import Level.Count.Comparison.GaussLogDefs
public import Level.Count.Lift.LiftRecords
public import Level.Count.Lift.LiftReplay

/-!
# From the right tail to the last normal table entry

The table uses every fourth point of the fine mesh. Only the first 15,325
indices enter the present calculation. Checking each segment includes both
its endpoint and all the charges it crosses. Adjacent segments must agree
on all four state variables.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss.Mesh
open LiftReplay

def baseLo : ℕ := 426480667245902612604266932060028192095
def baseHi : ℕ := 426480718086362992458981501851049610809

def price (i : ℕ) (s : Grid) : Bool :=
  auditCell 69314718055994530941713 69314718055994530941742
    baseLo baseHi i s.l s.u (bits packedLower (28 * i) 28) (bits packedUpper (28 * i) 28)

def good (i : ℕ) (s : Grid) : Bool :=
  (decide (15325 ≤ i) || price i s) &&
  (decide (i ≠ 3072) || decide (s.l = baseLo ∧ s.u = baseHi))

inductive Run : ℕ → Grid → ℕ → Grid → Prop where
  | nil (i : ℕ) (s : Grid) : Run i s i s
  | step {i j : ℕ} {s t : Grid} (hit : good i (s.four i) = true)
      (tail : Run i (s.four i) j t) : Run (i + 1) s j t

theorem Run.join {i j k : ℕ} {s t u : Grid} (h : Run i s j t) (g : Run j t k u) :
    Run i s k u := by
  induction h with
  | nil => exact g
  | step p _ ih => exact .step p (ih g)

def scan (i : ℕ) (t : Grid) : ℕ → Grid → Bool
  | 0, s => decide (s = t)
  | m + 1, s =>
    let next := s.four (i + m)
    good (i + m) next && scan i t m next

theorem checked {i m : ℕ} {s t : Grid} (h : scan i t m s = true) :
    Run (i + m) s i t := by
  induction m generalizing s with
  | zero =>
    have hs : s = t := of_decide_eq_true h
    subst t
    exact Run.nil i s
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    exact .step h.1 (ih h.2)

end CollatzLocal.Narrow.Gauss.Mesh
end
