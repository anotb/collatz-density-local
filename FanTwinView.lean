module
public import FanTwinViewTail

/-! An arbitrary bounded function of the exact rank and 79 terminal trits
can be priced from an earlier view, at the original groupTail cost. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
set_option maxHeartbeats 1200000

variable {J j : ℕ} {δ : ℝ}

theorem view_access (hj : J+71 ≤ j) (h75 : 75 ≤ j) (R : ℕ) (f : ℕ → ℕ → ℝ)
    (hb : ∀ k y : ℕ, y%3 ≠ 0 → |f k y| ≤ δ)
    (hf : ∀ k x y : ℕ, x%3 ≠ 0 → y%3 ≠ 0 → x ≡ y [MOD 3^79] → f k x = f k y) :
    ∃ M : Gale.View → ℝ, (∀ v, |M v| ≤ δ) ∧ ∀ x : ℕ, x%3 ≠ 0 →
      |mean maskLaw x (j-71) (fun w => f (rank w) (walk x w)) -
       mean maskLaw x J (fun w => M (Gale.view R (x,w)))| ≤ δ * groupTail R j := by
  obtain ⟨M,hm,he⟩ := truncate (by decide : 5 ≤ 79) J (j-71-J) R f hb hf
  rw [show J+(j-71-J)=j-71 by omega] at he
  refine ⟨M,hm,fun x hx => (he x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (view_tail h75 x R hx) ((abs_nonneg _).trans (hb 0 x hx))

theorem view_prefix (hj : J+71 ≤ j) (h75 : 75 ≤ j) (R : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (hb : ∀ p k y : ℕ, y%3 ≠ 0 → |f p k y| ≤ δ)
    (hf : ∀ p k x y : ℕ, x%3 ≠ 0 → y%3 ≠ 0 → x ≡ y [MOD 3^79] → f p k x = f p k y) :
    ∃ M : ℕ → Gale.View → ℝ, (∀ p v, |M p v| ≤ δ) ∧ ∀ p x : ℕ, x%3 ≠ 0 →
      |mean maskLaw x (j-71) (fun w => f p (rank w) (walk x w)) -
       mean maskLaw x J (fun w => M p (Gale.view R (x,w)))| ≤ δ * groupTail R j := by
  choose M hm he using fun p => view_access hj h75 R (f p) (hb p) (hf p)
  exact ⟨M,hm,he⟩

theorem view_variable {δ : ℕ → ℝ} (hj : J+71 ≤ j) (h75 : 75 ≤ j) (R : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (hb : ∀ p k y : ℕ, y%3 ≠ 0 → |f p k y| ≤ δ p)
    (hf : ∀ p k x y : ℕ, x%3 ≠ 0 → y%3 ≠ 0 → x ≡ y [MOD 3^79] → f p k x = f p k y) :
    ∃ M : ℕ → Gale.View → ℝ, (∀ p v, |M p v| ≤ δ p) ∧ ∀ p x : ℕ, x%3 ≠ 0 →
      |mean maskLaw x (j-71) (fun w => f p (rank w) (walk x w)) -
       mean maskLaw x J (fun w => M p (Gale.view R (x,w)))| ≤ δ p * groupTail R j := by
  choose M hm he using fun p => view_access hj h75 R (f p) (hb p) (hf p)
  exact ⟨M,hm,he⟩

#print axioms view_variable
#print axioms view_access
#print axioms view_prefix
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
