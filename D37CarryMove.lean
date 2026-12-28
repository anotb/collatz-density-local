module
public import D37CarryCore
public import Level.Five.GateBatchOrder
public import Level.Five.GateFoldWord

/-! Correctness of parallel reverse reconstruction. The term 88574 is
(3^11+1)/2. A mark changes the scale by exactly one factor of three. -/
@[expose] public section
namespace CollatzLocal.CarryCheck
open Batch Fold CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

private theorem tail_bit (v : BWord) (b : Bool) :
    numerator (v ++ [b]) = 2*numerator v + if b then 3^(ones v) else 0 := by
  induction v with
  | nil => cases b <;> rfl
  | cons a s ih =>
    cases a
    · simp [numerator, ih, CollatzPosDens.Level.FixedTime.ones]
    cases b <;> simp [numerator, ih, CollatzPosDens.Level.FixedTime.ones, pow_succ] <;> ring

def Evidence (d x z : ℕ) : Prop :=
  ∃ v : BWord, v.length = d ∧ z + CollatzPosDens.Level.FixedTime.ones v = 11 ∧
    x = 3^z*numerator v

theorem evidence_step {d x z : ℕ} (cost : 88574*(x%2) ≤ tmap x)
    (hv : Evidence d (tmap x - 88574*(x%2)) (z+x%2)) : Evidence (d+1) x z := by
  obtain ⟨v,hv,hc,hw⟩ := hv
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [h, Nat.add_zero] at hc
    rw [h, Nat.add_zero, Nat.mul_zero, Nat.sub_zero, tmap, ite_eq_left h] at hw
    refine ⟨v++[false], by simp [hv], by rw [ones_append]; exact hc, ?_⟩
    rw [tail_bit, ite_eq_right (by decide), Nat.add_zero,
      Nat.mul_left_comm, ← hw]
    omega
  rw [h, tmap, ite_eq_right (by omega), Nat.mul_one] at cost hw
  rw [h] at hc
  have hp : 3* (3^z * 3^(CollatzPosDens.Level.FixedTime.ones v)) = 177147 := by
    rw [← pow_add, ← pow_succ', show z+CollatzPosDens.Level.FixedTime.ones v+1 = 11 by omega]
    decide
  rw [pow_succ', Nat.mul_assoc] at hw
  refine ⟨v++[true], by simp [hv], ?_, ?_⟩
  · rw [ones_append]
    change z + (CollatzPosDens.Level.FixedTime.ones v + 1) = 11
    omega
  rw [tail_bit, ite_eq_left rfl, mul_add, Nat.mul_left_comm (3^z) 2]
  omega

variable {n d A w c : ℕ} {f g : ℕ → ℕ}

theorem no_borrow (hf : Clean n f) (hg : Clean n g)
    (h : (vec n g + mask n - vec n f) &&& mask n = mask n) :
    ∀ i < n, f i ≤ g i := by
  have hlo (i : ℕ) (hi : i < n) : f i ≤ g i + high := by
    have := hf i hi
    omega
  have hhi : Fits n (fun i => g i + high - f i) := by
    intro i hi
    have := hg i hi
    change g i + high - f i < base
    rw [twice]
    omega
  rw [mask_eq, vec_sum, vec_diff hlo, vec_mask hhi (const_fits (by decide))] at h
  have hz := vec_inj (fun _ _ => (Nat.and_le_right ..).trans_lt (by decide : high < base))
    (const_fits (by decide : high < base)) h
  intro i hi
  have hv := hz i hi
  rw [top_bit (hhi i hi)] at hv
  change (if high ≤ g i + high - f i then high else 0) = high at hv
  have hp : 0 < high := by decide
  split at hv <;> omega

theorem backwards (hf : Fits n f) (hg : ∀ i < n, g i + d ≤ 40)
    (h : backward (repeatOnes n) (mask n) d (vec n f) (vec n g) = true) :
    ∀ i < n, Evidence d (f i) (g i) := by
  induction d generalizing f g with
  | zero =>
    simp only [backward, Bool.and_eq_true, Nat.beq_eq, copies] at h
    have hfit : Fits n g := fun i hi => (show g i ≤ 40 by have := hg i hi; omega).trans_lt
      (by decide : 40 < base)
    have he := vec_inj hfit (const_fits (by decide : 11 < base)) h.2
    intro i hi
    exact ⟨[], rfl, by rw [he i hi]; rfl, by rw [vec_vanish h.1 i hi, numerator, mul_zero]⟩
  | succ d ih =>
    simp only [backward, Bool.and_eq_true, Nat.beq_eq, move_eq hf] at h
    simp only [low_eq hf, vec_mul, vec_sum] at h
    have hx := clean_of hf h.1.1.1
    have hy := clean_of (moved hx) h.1.1.2
    have ht : Clean n (fun i => 88574*(f i%2)) := by
      intro i _
      change 88574 * (f i % 2) < high
      unfold high
      omega
    have le := no_borrow ht hy h.1.2
    have e := h.2
    rw [vec_diff le] at e
    have g' : ∀ i < n, g i + f i % 2 + d ≤ 40 := by
      intro i hi
      have := hg i hi
      omega
    have f' : Fits n (fun i => tmap (f i) - 88574*(f i%2)) :=
      fun i hi => (Nat.sub_le ..).trans_lt (moved hx i hi)
    exact fun i hi => evidence_step (le i hi) (ih f' g' e i hi)

theorem words (h : checkWords w c n A) (i : ℕ) (hi : i < n) :
    ∃ v : BWord, v.length = w ∧ CollatzPosDens.Level.FixedTime.ones v = 11 ∧
      numerator v = c + 531441*digit A i := by
  obtain ⟨hn, hw, hc, ho, hb⟩ := h
  have hA : A < base^n := by rw [← bound_pow]; exact ho.1
  have hR := (ordered_data hn (by decide) ho).2
  rw [copies, ← vec_digit hA, vec_mul, vec_sum, ← vec_zero n] at hb
  have fits : Fits n (fun i => c + 531441*digit A i) := by
    intro j hj
    have h := (Finset.mem_Ico.mp (hR j hj)).2
    change c + 531441*digit A j < base
    unfold base
    omega
  obtain ⟨v,hv,hc',e⟩ := backwards fits (g := fun _ => 0)
    (d := w) (fun _ _ => by simpa using hw) hb i hi
  exact ⟨v,hv,by simpa using hc',by simpa using e.symm⟩

#print axioms evidence_step
#print axioms backwards
#print axioms words
end CollatzLocal.CarryCheck
end
