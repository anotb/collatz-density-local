module
public import FanGaleEndWeightCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The entropy price after 26 letters, then uniformly at every later date. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
namespace End
set_option maxHeartbeats 120000000
set_option maxRecDepth 18000

def lookup (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | i+1 => f (i+1)

theorem lookup_eq (f : ℕ → ℕ) : lookup f=f := by
  funext i
  cases i <;> rfl

def propagated (d : ℕ) : ℕ → ℕ → ℕ
  | 0 => seed
  | t+1 => fee d (lookup (propagated d t))

theorem propagated_ok {d : ℕ} (hd : 6≤d) (t : ℕ) :
    Holds d t (propagated d t) := by
  induction t with
  | zero => exact seed_holds hd
  | succ t ih =>
    rw [propagated,lookup_eq]
    exact advance hd ih

def scan (f : ℕ → ℕ) (u : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (lookup f n ≤ u) && scan f u n

theorem scan_spec {f : ℕ → ℕ} {u n : ℕ} (h : scan f u n) {i : ℕ} (hi : i<n) : f i≤u := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true,lookup_eq,decide_eq_true_eq] at h
    by_cases hk : i=n
    · exact hk.symm ▸ h.1
    · exact ih h.2 (by omega)

set_option profiler true in
theorem table : scan (propagated 6 26) 138564 729 = true := by decide +kernel

theorem score_bound (x : ℕ) (hx : x%3≠0) : score x 26 ≤ 0.11432 := by
  have hc : propagated 6 26 (x%3^6) ≤ 138564 := scan_spec table (by exact Nat.mod_lt _ (by decide))
  have h := (propagated_ok (by decide : 6≤6) 26 x hx).trans (Nat.cast_le.mpr hc)
  push_cast at h
  linarith only [h]

end End

theorem endWeightSharp {x t : ℕ} (hx : x%243=146) (ht : 26≤t) :
    mean maskLaw x t (fun w => lg (maskW (walk x w)/maskW x)) ≤ 0.11432 := by
  rw [End.entry_score hx]
  exact End.persist End.score_bound ht x (by omega)

theorem endWeight {x t : ℕ} (hx : x%243=146) (ht : 26≤t) :
    mean maskLaw x t (fun w => lg (maskW (walk x w)/maskW x)) ≤ 0.19 :=
  (endWeightSharp hx ht).trans (by norm_num)

#print axioms endWeightSharp
#print axioms endWeight
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
