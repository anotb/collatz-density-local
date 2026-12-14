module

public import Level.Count.Selection.ProfilePotential
public import Level.Count.Shift.ShiftScale

/-!
# Verifying the balanced-row radii

There are at most 18 rows in the schedules. Both parities of an initial
row length are covered by checking every state up to 18 slots per row.
The two digit options are evaluated independently at each state.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

def checkBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m + 1 => f m && checkBelow f m

theorem checkBelow_sound {f : ℕ → Bool} {m : ℕ} (h : checkBelow f m = true)
    {i : ℕ} (hi : i < m) : f i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [checkBelow, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | ht
    · exact h.1
    exact ih h.2 ht

/-- The one-bit move may always take the larger of the successor
potentials. The two-bit move also uses the cheaper sign. -/
def both (x y : ℕ) : ℕ :=
  max (max x y + 1000) (min x y + costHi (min 661 (max x y - min x y)))

def potentialNext (n k j : ℕ) : ℕ :=
  let x := potential n (k-1) (j-1)
  let y := potential n (k-1) (j+1)
  if j = 0 then y + 1000 else
    if j < n ∧ j < k then both x y else x + 1000

def potentialTest (n : ℕ) : Bool :=
  checkBelow (fun k => checkBelow (fun j =>
    potential n (k+1) j == potentialNext n (k+1) j) (n+1)) (18*n)

@[simp] theorem potential_zero (n j : ℕ) : potential n 0 j = 0 := by simp [potential]
@[simp] theorem radius_zero (v : ℕ) : radius 0 v = 0 := by simp [radius]

theorem potential_step_of_check {n k j : ℕ} (h : potentialTest n = true)
    (hk : 0 < k) (hk' : k ≤ 18*n) (hj : j ≤ n) :
    potential n k j = potentialNext n k j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact eq_of_beq (checkBelow_sound (checkBelow_sound h hk') (Nat.lt_succ_of_le hj))

theorem both_bound {x y : ℕ} (h : x ≤ y) :
    both x y ≤ y + costLo (min 661 (y-x)) ∧
    (both x y ≤ y + 1000 ∨ both x y ≤ x + costHi (min 661 (y-x))) := by
  simp only [both, min_eq_left h, max_eq_right h, costLo, costHi]
  omega

end CollatzLocal.Narrow.Gauss
end
