module
public import FanMaskData

/-! Integer test for a mask potential. The marked successor is known
modulo 2187 at eight input trits. Test the largest of its three lifts. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.RankCert

set_option maxHeartbeats 1500000

/-- Read 41-bit entries in blocks of 729. On units, 2x/3 rounded down
is the zero-based index in the increasing list of unit residues. -/
def read (blocks : ℕ → ℕ) (x : ℕ) : ℕ :=
  let i := 2*x/3
  Nat.land (Nat.shiftRight (blocks (i/729)) (41*(i%729))) 2199023255551

def lifted (P : ℕ → ℕ) (u : ℕ) : ℕ :=
  let y := (2*u-1)/3%2187
  max (P y) (max (P (y+2187)) (P (y+4374)))

def test (P : ℕ → ℕ) (lo hi b a c L R u : ℕ) : Bool :=
  Nat.beq (u%3) 0 ||
    (Nat.ble lo (P u) && Nat.ble (P u) hi &&
     Nat.ble (L * (maskA u * (b * P (2*u%6561)) + maskB u * (c + a * lifted P u)))
       (R * (maskWN u * P u)))

def scan (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (start+n) && scan f start n

def Valid (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → f i = true

theorem from_scan (f : ℕ → Bool) (lo n : ℕ) (h : scan f lo n = true) :
    Valid f lo (lo+n) := by
  induction n with
  | zero => intro i h₁ h₂; omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    intro i h₁ h₂
    by_cases he : i = lo+n
    · exact he.symm ▸ h.1
    · exact ih h.2 i h₁ (by omega)

theorem combine {f : ℕ → Bool} {a b c : ℕ} (l : Valid f a b) (r : Valid f b c) :
    Valid f a c := by
  intro i hi hj
  by_cases h : i < b
  · exact l i hi h
  · exact r i (Nat.le_of_not_lt h) hj

def Bounds (V : ℕ → ℕ) (lo hi b a c L R : ℕ) : Prop :=
  ∀ x, x%3 ≠ 0 → lo ≤ V x ∧ V x ≤ hi ∧
    L * (maskA x * (b * V (2*x)) + maskB x * (c + a * V (move x true))) ≤
      R * (maskWN x * V x)

private theorem lift_le (P : ℕ → ℕ) (x : ℕ) (hx : x%3 ≠ 0) :
    P (move x true % 6561) ≤ lifted P (x%6561) := by
  let y := (2*(x%6561)-1)/3%2187
  have h : move x true % 2187 = y := by
    simp only [move,ite_true]
    unfold y
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (2*(x%6561)-1)]
    have he : (2*x-1)%6561 = (2*(x%6561)-1)%6561 := by omega
    exact congrArg (· / 3) he
  have cases3 : move x true % 6561 = y ∨ move x true % 6561 = y+2187 ∨
      move x true % 6561 = y+4374 := by omega
  change P _ ≤ max (P y) (max (P (y+2187)) (P (y+4374)))
  rcases cases3 with e|e|e
  · rw [e]; exact le_max_left _ _
  · rw [e]; exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [e]; exact (le_max_right _ _).trans (le_max_right _ _)

/-- The test of 6561 residues suffices at every unit, with arbitrary higher trits. -/
theorem certify (P : ℕ → ℕ) (lo hi b a c L R : ℕ)
    (hv : Valid (test P lo hi b a c L R) 0 6561) :
    Bounds (fun x => P (x%6561)) lo hi b a c L R := by
  intro x hx
  have h := hv (x%6561) (Nat.zero_le _) (Nat.mod_lt x (by decide))
  simp only [test,Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true,Nat.ble_eq] at h
  rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 6561)] at h
  obtain ⟨⟨hl,hu⟩,hs⟩ := h.resolve_left hx
  have hA : maskA (x%6561) = maskA x := by
    rw [← maskA_mod (x%6561),Nat.mod_mod_of_dvd x (by decide : 243 ∣ 6561),maskA_mod]
  have hB : maskB (x%6561) = maskB x := by
    rw [← maskB_mod (x%6561),Nat.mod_mod_of_dvd x (by decide : 243 ∣ 6561),maskB_mod]
  have hW : maskWN (x%6561) = maskWN x := by
    rw [← maskWN_mod (x%6561),Nat.mod_mod_of_dvd x (by decide : 243 ∣ 6561),maskWN_mod]
  rw [hA,hB,hW,Nat.mul_mod_mod] at hs
  exact ⟨hl,hu,le_trans (Nat.mul_le_mul_left L (Nat.add_le_add_left
    (Nat.mul_le_mul_left (maskB x) (Nat.add_le_add_left
      (Nat.mul_le_mul_left a (lift_le P x hx)) c)) _)) hs⟩

#print axioms from_scan
#print axioms combine
#print axioms certify
end CollatzLocal.TritCube.Path.Fan.RankCert
end
