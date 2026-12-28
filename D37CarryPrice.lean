module
public import D37CarrySearch
public import D37CarryMask
public import D37CarryRows

/-! Read a class-dependent price. Only rank eight needs a new partial mask.
The existing uniform bounds suffice at ranks nine through thirteen. -/
@[expose] public section
namespace CollatzLocal.CarryCheck
open Batch Fold Narrow.DensityRoute.Port.Header.Five
open Narrow.DensityRoute.Port.Header (fit)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {F : ℕ → ℕ} {L : List (ℕ × ℕ)} {a n p T i : ℕ}

theorem test_fee (h : testFee F L a n = true) :
    ∀ i, a ≤ i → i < a+n → F i ≠ 0 → (seek (F i) L).testBit i = true := by
  induction n with
  | zero => intros;omega
  | succ n ih =>
    simp only [testFee,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at h
    intro j hj hu hn
    by_cases he : j = a+n
    · subst j
      exact h.1.resolve_left hn
    exact ih h.2 j hj (by omega) hn

theorem FeeTest.sound (h : FeeTest F L a n) :
    ∀ i, a ≤ i → i < n → F i ≠ 0 → (seek (F i) L).testBit i = true := by
  induction h with
  | piece e => exact test_fee e
  | @add a b c _ _ ih jh =>
    intro i hi hu
    by_cases e : i < b
    · exact ih i hi e
    exact jh i (by omega) hu

theorem Screened.read (h : Screened L) (hbit : (seek p L).testBit i = true) :
    screen p (seek p L) = true := by
  induction h with
  | nil => simp [seek] at hbit
  | @cons u T r hu hr ih =>
    rw [seek] at hbit ⊢
    by_cases h : p=u
    · subst p
      simpa using hu
    rw [ite_eq_right h] at hbit ⊢
    exact ih hbit

theorem repeat_bit (k x : ℕ) (hx : x < 6561 * 3^k) (ht : T.testBit (x%6561) = true) :
    (copiesOf T k).testBit x = true := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, mul_one] at hx
    rwa [Nat.mod_eq_of_lt hx] at ht
  | succ k ih =>
    rw [pow_succ,← mul_assoc] at hx
    simp only [copiesOf,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases h : x < 6561*3^k
    · exact .inl (.inl (ih _ h ht))
    by_cases h₂ : x < 2*(6561*3^k)
    · refine .inl (.inr ⟨by omega,ih _ (by omega) ?_⟩)
      rwa [show (x-6561*3^k)%6561=x%6561 by omega]
    refine .inr ⟨by omega,ih _ (by omega) ?_⟩
    rwa [show (x-2*(6561*3^k))%6561=x%6561 by omega]

theorem prices {t : ℕ} (hf : FeeTest F L 0 6561) (hs : Screened L)
    (ht : t < 6561) (hu : t%3 ≠ 0) (hp : 4601 ≤ F t) : Prices t (F t) := by
  intro k hk hk' x hx hmod
  have hg := hf.sound t (by omega) ht (by omega)
  rcases (show k=8 ∨ 9 ≤ k by omega) with rfl|h
  · have hc := hs.read hg
    simp only [screen,Nat.beq_eq] at hc
    have he : (copiesOf (seek (F t) L) 6).testBit x = true := by
      apply repeat_bit _ _ hx
      change x%6561=t at hmod
      rwa [hmod]
    have hb := congrArg (fun y : ℕ => y.testBit x) hc
    simp only [Nat.testBit_and,he,Bool.true_and] at hb
    obtain ⟨l,hl,hn,hr,hb'⟩ := Small.search_sound hb
    rw [one_mul] at hr hb'
    refine ⟨_,hb',?_,l,hl,hn,rfl⟩
    exact Eq.trans hr (Nat.mod_eq_of_lt hx)
  have hx' : ¬3 ∣ x := by
    have hm : x%3=t%3 := by
      rw [← hmod,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3^8)]
    exact fun eq => hu (hm.symm.trans (Nat.mod_eq_zero_of_dvd eq))
  obtain ⟨w,_,hw,he,hb⟩ := Narrow.Compact.bounded9to13 h hk' x hx'
  obtain ⟨v,hv,ho,hn⟩ := fit 38 w (hb.trans_lt (by decide))
  have hr := to_marks v
  rw [hv,ho,hw,hn] at hr
  refine ⟨numerator w,?_,Eq.trans he (Nat.mod_eq_of_lt hx),hr⟩
  exact hb.trans ((by decide : 22000000000 ≤ 3^14*4600).trans
    (Nat.mul_le_mul_left _ (by omega)))

#print axioms repeat_bit
#print axioms prices
end CollatzLocal.CarryCheck
end
