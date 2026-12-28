module
public import D37DurationCore
public import D37SourceDuration

/-! A supersolution replaces 32 full-table substitutions. Its error after
32 substitutions is at most 11 in the integer units used here. -/
@[expose] public section
namespace CollatzLocal.DurCheck
open Narrow.DensityRoute.Port.Source.Duration
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {F : ℕ → ℕ} {a b : ℕ}

theorem test_sound (h : test F a b = true) : ∀ i, a ≤ i → i < a+b → row F i = true := by
  induction b with
  | zero => intros; omega
  | succ b ih =>
    simp only [test, Bool.and_eq_true] at h
    intro i hl hu
    by_cases he : i = a+b
    · exact he.symm ▸ h.1
    exact ih h.2 i hl (by omega)

theorem Verified.sound (h : Verified F a b) : ∀ i, a ≤ i → i < b → row F i = true := by
  induction h with
  | piece e => exact test_sound e
  | @add a b c _ _ ih jh =>
    intro i hl hu
    by_cases hi : i < b
    · exact ih i hl hi
    exact jh i (le_of_not_gt hi) hu

def aux (F : ℕ → ℕ) (x : ℕ) := envelope F (x%Q)
def err : ℕ → ℕ
  | 0 => (120000*scale+5238)/5239
  | n+1 => (4761*err n+9999)/10000

theorem row_spec (h : Verified F 0 modSize) {i : ℕ} (hi : i < Q) :
    weight F i ≤ 12*scale ∧
    (i%3 ≠ 0 → scale ≤ weight F i) ∧
    10000*weight F i + 4761*aux F (4*i+1) ≤ 10000*envelope F i ∧
    4761*(aux F (4*i+1)+11) ≤ 7522*read (weight F) (3*i+1) ∧
    6900*(aux F (2*i+1)+11) ≤ 7522*read (weight F) (3*i+2) := by
  have e := h.sound i (Nat.zero_le _) hi
  simp only [row, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at e
  exact ⟨e.1.1.1.1,fun hn => e.1.1.1.2.resolve_left hn, e.1.1.2, e.1.2, e.2⟩

theorem recurrence (h : Verified F 0 modSize) (x : ℕ) :
    10000*read (weight F) x + 4761*aux F (4*x+1) ≤ 10000*aux F x := by
  have e := (row_spec h (Nat.mod_lt x (by decide : 0 < Q))).2.2.1
  have hm : (4*(x%Q)+1)%Q = (4*x+1)%Q := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  unfold aux at *
  rw [hm] at e
  exact e

private theorem step {w b l u e : ℕ}
    (hw : 10000*w + 4761*b ≤ 10000*l) (hu : u ≤ b + e) :
    w + (4761*u+9999)/10000 ≤ l + (4761*e+9999)/10000 := by omega

theorem upper_le (h : Verified F 0 modSize) (x n : ℕ) :
    upper (weight F) scale x n ≤ aux F x + err n := by
  induction n generalizing x with
  | zero => exact Nat.le_add_left (err 0) (aux F x)
  | succ n ih => exact step (recurrence h x) (ih (4*x+1))

theorem integer_rows (h : Verified F 0 modSize) : IntegerRows (weight F) scale := by
  refine ⟨by decide, fun _ hi => (row_spec h hi).1, fun _ hi => (row_spec h hi).2.1, ?_⟩
  intro x hx _ hn
  have ht : err 32 = 11 := by decide +kernel
  have hi : x/3 < Q := by omega
  have r := row_spec h hi
  rcases (show x = 3*(x/3)+1 ∨ x = 3*(x/3)+2 by omega) with he | he
  · have hu := upper_le h (4*(x/3)+1) 32
    rw [ht] at hu
    have i : initial x = 4*(x/3)+1 := by
      unfold initial head
      rw [ite_eq_left (by omega)]
      omega
    have b := r.2.2.2.1
    rw [← he] at b
    rw [i, head, ite_eq_left (by omega)]
    omega
  · have hu := upper_le h (2*(x/3)+1) 32
    rw [ht] at hu
    have i : initial x = 2*(x/3)+1 := by
      unfold initial head
      rw [ite_eq_right (by omega)]
      omega
    have b := r.2.2.2.2
    rw [← he] at b
    rw [i, head, ite_eq_right (by omega)]
    omega

#print axioms recurrence
#print axioms upper_le
#print axioms integer_rows
end CollatzLocal.DurCheck
end
