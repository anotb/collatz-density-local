module
public import PriceAdvance
public import PlusRead
public import PlusCount

/-!
# Improving any certified table at its root

The Bellman update is monotone. If a bounded table satisfies all the
rows, every finite iterate of the clipped update satisfies them too.
A smaller input may be used to bound the value of the iterate at just
one starting state. No row from that smaller input is assumed valid.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Improve
open Pack CollatzLocal.Batch

set_option maxHeartbeats 900000

variable {m e n r k f C t : ℕ} {p : Prices m e} {v w : ℕ → ℕ → ℕ}

def Below (v w : ℕ → ℕ → ℕ) := ∀ c z, c ≤ 13 → v c z ≤ w c z

theorem monotone (h : Below v w) : Below (advance p v) (advance p w) := by
  intro c z hc
  unfold advance due
  apply min_le_min_left
  apply Nat.div_le_div_right
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (h _ _ (min_le_left ..))) ?_
  split
  · exact le_rfl
  split
  · exact Nat.mul_le_mul_left _ (h _ _ hc)
  split
  · exact Nat.mul_le_mul_left _ (h _ _ (by omega))
  exact le_rfl

theorem compare_turns (h : Below v w) (t : ℕ) :
    Below (turns p v t) (turns p w t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact monotone ih

theorem carries (h : Below w (advance p w)) (t : ℕ) :
    Below (turns p w t) (advance p (turns p w t)) := by
  induction t with
  | zero => exact h
  | succ t ih => exact monotone ih

private theorem due0 (p : Prices m e) (v : ℕ → ℕ → ℕ) (c z : ℕ) :
    due p v c (3*z) = p.a * v (min 13 (c+2)) (12*z+1) := by
  rw [due,show 3*z%3 = 0 by omega,show 4*(3*z)+1 = 12*z+1 by omega]
  simp

private theorem due1 (p : Prices m e) (v : ℕ → ℕ → ℕ) (c z : ℕ) :
    due p v c (3*z+1) = p.a * v (min 13 (c+2)) (12*z+5) +
      (if c = 0 then 0 else p.b*v c (4*z+1)) := by
  rw [due,ite_eq_left (by omega : (3*z+1)%3 = 1),
    show 4*(3*z+1)+1 = 12*z+5 by omega,
    show (4*(3*z+1)-1)/3 = 4*z+1 by omega]

private theorem due2 (p : Prices m e) (v : ℕ → ℕ → ℕ) (c z : ℕ) :
    due p v c (3*z+2) = p.a * v (min 13 (c+2)) (12*z+9) +
      (if c = 0 then 0 else p.d*v (c-1) (2*z+1)) := by
  rw [due,ite_eq_right (by omega : (3*z+2)%3 ≠ 1),
    ite_eq_left (by omega : (3*z+2)%3 = 2),
    show 4*(3*z+2)+1 = 12*z+9 by omega,
    show (2*(3*z+2)-1)/3 = 2*z+1 by omega]

theorem to_advance (upper : ∀ c z, c ≤ 13 → w c z ≤ 134217727)
    (rows : ∀ c z, c ≤ 13 → row p w c z) : Below w (advance p w) := by
  intro c y hc
  unfold advance
  refine le_min (upper c y hc) ((Nat.le_div_iff_mul_le (by decide)).mpr ?_)
  rw [Nat.mul_comm]
  obtain ⟨h₀,h₁,h₂⟩ := rows c (y/3) hc
  rw [← due0] at h₀
  rw [← due1] at h₁
  rw [← due2] at h₂
  rcases show y=3*(y/3) ∨ y=3*(y/3)+1 ∨ y=3*(y/3)+2 by omega with h | h | h
  · simpa only [← h] using h₀
  · simpa only [← h] using h₁
  · simpa only [← h] using h₂

theorem to_rows (h : Below w (advance p w)) (c z : ℕ) (hc : c ≤ 13) : row p w c z := by
  have le (y : ℕ) : 268435456*w c y ≤ due p w c y := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp ((h c y hc).trans (min_le_right ..))
  unfold row
  rw [← due0, ← due1, ← due2]
  exact ⟨le _,le _,le _⟩

theorem better (upper : ∀ c z, c ≤ 13 → w c z ≤ 134217727)
    (rows : ∀ c z, c ≤ 13 → row p w c z) (lower : Below v w)
    (charge : 134217727 ≤ f * turns p v t 1 5) : Certificate p f := by
  have good := carries (to_advance upper rows) t
  have tip := charge.trans (Nat.mul_le_mul_left f (compare_turns (p:=p) lower t 1 5 (by decide)))
  have pos : 0 < turns p w t 1 5 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at tip
    omega
  exact ⟨turns p w t, pos, fun c y hc =>
    ((good c y hc).trans (min_le_left ..)).trans tip, to_rows good⟩

theorem field_eq (hn : 0 < n) (s : ℕ → ℕ) (z : ℕ) :
    field n r s z = value n r s z := by
  rw [field,value,clean_digit (Nat.mod_lt _ hn),digit,Nat.shiftRight_eq_div_pow,pow_mul,base_two]

/-- Pointwise rows without hiding the witness, at any cap. -/
def branch (p : Prices m e) (C : ℕ) (w : ℕ → ℕ → ℕ) (c i : ℕ) : Prop :=
  268435456 * w c (3*i) ≤ p.a * w (min C (c+2)) (12*i+1) ∧
  268435456 * w c (3*i+1) ≤ p.a * w (min C (c+2)) (12*i+5) +
    (if c = 0 then 0 else p.b * w c (4*i+1)) ∧
  268435456 * w c (3*i+2) ≤ p.a * w (min C (c+2)) (12*i+9) +
    (if c = 0 then 0 else p.d * w (c-1) (2*i+1))

theorem panel {u s : ℕ → ℕ → ℕ}
    (hn : 6 ≤ n) (hk : n ≤ 2^k) (hr : 0 < r)
    (cov : ∀ c ≤ C, ∀ h < r,
      test n r k p.a (if c = 0 then 0 else p.b) (if c = 0 then 0 else p.d)
        (u c) (u (min C (c+2))) (s c) (s (c-1)) h = true) :
    (∀ c z, c ≤ C → field n r (s c) z ≤ value n (3*r) (u c) z) ∧
    (∀ c z, c ≤ C → branch p C (fun j => value n (3*r) (u j)) c z) := by
  have rows (c : ℕ) (hc : c ≤ C) (z : ℕ) :=
    lifted hn hk hr (by have := p.small; split <;> omega) (cov c hc) z
  have side (c z : ℕ) (hc : c ≤ C) : value n r (s c) z ≤ value n (3*r) (u c) z := by
    obtain ⟨h₀,h₁,h₂,_⟩ := rows c hc (z/3)
    rcases show z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 by omega with h | h | h
    · rwa [show 3*(z/3)+0 = z by omega] at h₀
    · rwa [show 3*(z/3)+1 = z by omega] at h₁
    · rwa [show 3*(z/3)+2 = z by omega] at h₂
  refine ⟨fun c z hc => (field_eq (by omega) (s c) z).trans_le (side c z hc),?_⟩
  intro c z hc
  obtain ⟨_,_,_,h₀,h₁,h₂⟩ := rows c hc z
  refine ⟨h₀,h₁.trans (Nat.add_le_add_left ?_ _),h₂.trans (Nat.add_le_add_left ?_ _)⟩
  · split
    · rw [zero_mul]
    exact Nat.mul_le_mul_left _ (side _ _ hc)
  · split
    · rw [zero_mul]
    exact Nat.mul_le_mul_left _ (side (c-1) _ (by omega))

#print axioms compare_turns
#print axioms carries
#print axioms better
#print axioms field_eq
#print axioms panel
end CollatzLocal.Narrow.RangePlus.Improve
end
