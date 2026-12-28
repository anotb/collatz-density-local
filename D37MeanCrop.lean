module
public import D37MeanLane

/-! Truncation and the two lanes that receive stopping payments. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open _root_.CollatzLocal.Batch Finset
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def upper (b : ℕ) := if b=0 then 311 else 314

def birth (t i : ℕ) := if i < 2*skip t then Settle.cash (upper i) (first t) else 0

def blank (t i : ℕ) := if i < 2*skip t then 0 else cap-1

def delta (t A i : ℕ) :=
  if i < 2*skip t then Settle.cash (upper i) (first t) else digit A i % cap

variable {n t c k i A : ℕ}

theorem extras (hl : 67 ≤ t) (ht : t < 588) : skip t ≤ 1 ∧ 2 ≤ width t ∧
    first (t+1) = first t+skip t ∧ width (t+1) + 2*skip t ≤ width t+2 := by
  obtain ⟨h,_,h1,h2,h3,h4⟩ := geometry t ht hl
  unfold skip width
  omega

theorem reps_cut (hk : k ≤ n) :
    reps k = vec n (fun i => if i < k then 1 else 0) := by
  induction n, hk using Nat.le_induction with
  | base =>
    rw [eq_reps,Batch.ones]
    exact vec_congr fun i hi => (ite_eq_left hi).symm
  | succ n hn ih =>
    rw [vec_last,ite_eq_right (by omega : ¬n<k),Nat.mul_zero,Nat.add_zero]
    exact ih

theorem blank_eq (hl : 67 ≤ t) (ht : t < 588) :
    Transport.mask t = vec (width t) (blank t) := by
  obtain ⟨h,h',_⟩ := extras hl ht
  have hc : ∀ i < width t, (if i < 2*skip t then 1 else 0) ≤ (1:ℕ) :=
    fun _ _ => by split <;> decide
  rw [Transport.mask,reps_cut (by omega : 2*skip t ≤ width t),eq_reps,Batch.ones,
    vec_diff hc,Nat.mul_comm,vec_mul]
  refine vec_congr fun i _ => ?_
  dsimp [blank]
  split <;> simp

theorem birth_eq (hl : 67 ≤ t) (ht : t < 588) :
    payment t = vec (width t) (birth t) := by
  obtain ⟨h,h',_⟩ := extras hl ht
  obtain ⟨m,hm⟩ : ∃ m, width t = m+1+1 := ⟨width t-2,by omega⟩
  rw [hm,vec_step,vec_step]
  have hz : vec m (fun i => birth t (i+1+1)) = 0 :=
    (vec_congr (g:=fun _ => 0) fun i _ => ite_eq_right (by omega : ¬ i+1+1<2*skip t)).trans
      (vec_zero _)
  rw [hz,Nat.mul_zero,Nat.add_zero]
  rcases show skip t=0 ∨ skip t=1 by omega with h|h
  · simp [payment,birth,h]
  simp [payment,birth,h,upper,eq_x]

theorem cash_lt (u j : ℕ) : Settle.cash u j < cap := Nat.mod_lt _ (by decide : 0<2^38)
theorem cap_pos : 0 < cap := by decide +kernel

theorem delta_small (t A n : ℕ) : Small n (delta t A) := by
  intro i _
  unfold delta
  split
  · exact cash_lt _ _
  exact Nat.mod_lt _ cap_pos

theorem crop (hl : 67 ≤ t) (ht : t < 588) (A : ℕ) :
    payment t + (A &&& Transport.mask t) = vec (width t) (delta t A) := by
  have hb : Fits (width t) (blank t) := by
    intro i _
    unfold blank
    split
    · exact base_pos
    exact (by decide +kernel : cap-1 < base)
  have he : A &&& Transport.mask t = vec (width t) (fun i => digit A i &&& blank t i) := by
    rw [blank_eq hl ht]
    apply digits_eq ((Nat.and_le_right ..).trans_lt (vec_lt hb))
    intro i hi
    rw [digit_mask,digit_vec hb hi]
  rw [he,birth_eq hl ht,vec_sum]
  refine vec_congr fun i _ => ?_
  simp only [birth,blank,delta]
  split
  · rw [Nat.and_zero,Nat.add_zero]
  rw [Nat.zero_add,cap,Nat.and_two_pow_sub_one_eq_mod]

def raw (f : ℕ → ℕ) (t q : ℕ) :=
  credit (guard t) (p0 q) (p1 q) (band f (guard t) (c0 q) (w0 q) <<< (128*skip t))
    (band f (guard t) (c1 q) (w1 q) >>> (128*(1-skip t)))

theorem update_eq (hl : 67 ≤ t) (ht : t < 588) (f : ℕ → ℕ) (q : ℕ) :
    update f t q = vec (width t) (delta t (raw f t q)) := crop hl ht _

theorem digit_above {A n i : ℕ} (ha : A < base^n) (hi : n ≤ i) :
    digit A i = 0 := by
  rw [digit,Nat.div_eq_of_lt (ha.trans_le (Nat.pow_le_pow_right base_pos hi)),Nat.zero_mod]

theorem cutoff (h : 588 ≤ t) (c : ℕ) : actual t c = 0 := by
  rw [actual,Nat.sub_eq_zero_of_le h]
  rfl

theorem state_lt (hl : 67 ≤ t) (c : ℕ) : actual t c < base ^ width t := by
  rcases lt_or_ge t 588 with ht|ht
  · by_cases hc : c < M
    · rw [forward ht hc,update_eq hl ht]
      exact vec_lt (delta_small _ _ _).fits
    rw [outside (le_of_not_gt hc)]
    exact pow_pos base_pos _
  rw [cutoff ht]
  exact pow_pos base_pos _

theorem state_small (hl : 67 ≤ t) (c i : ℕ) : digit (actual t c) i < cap := by
  rcases lt_or_ge i (width t) with hi|hi
  · by_cases ht : t < 588
    · by_cases hc : c < M
      · rw [forward ht hc,update_eq hl ht,digit_vec (delta_small _ _ _).fits hi]
        exact delta_small _ _ _ i hi
      rw [outside (le_of_not_gt hc),digit,Nat.zero_div,Nat.zero_mod]
      exact cap_pos
    rw [cutoff (le_of_not_gt ht),digit,Nat.zero_div,Nat.zero_mod]
    exact cap_pos
  rw [digit_above (state_lt hl c) hi]
  exact cap_pos

theorem state_get (hl : 67 ≤ t) (ht : t < 588) (hc : c<M) (hi : i<width t) :
    digit (actual t c) i = delta t (raw (actual (t+1)) t (grid c)) i := by
  rw [forward ht hc,update_eq hl ht,digit_vec (delta_small _ _ _).fits hi]

#print axioms crop
#print axioms state_lt
#print axioms state_small
#print axioms state_get
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
