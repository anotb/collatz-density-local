module

public import Level.Route.MDefs
import all Level.Five.PriceMoment

/-!
# Binary choices with nonconstant costs

At a bit of cost p the two outputs differ by an odd coefficient.
The coefficient may depend on all choices already made. The moment
estimate depends on the sum of the squared costs down each path.
-/

@[expose] public section
namespace FourRoute.Wide

open Finset Real
open Route.Moment (volume)

/-- m binary decisions, total cost at most r and squared cost d.
The relation R records the cost and the integer displacement. -/
inductive Choices : ℕ → ℕ → ℕ → (ℕ → ℤ → Prop) → Prop
  | done {R : ℕ → ℤ → Prop} (h : R 0 0) : Choices 0 0 0 R
  | map {m r d : ℕ} {U R : ℕ → ℤ → Prop} (a : ℤ) (h : Choices m r d U)
      (sub : ∀ j w, U j w → R j (a + w)) : Choices m r d R
  | bit {m r d p : ℕ} {c : ℤ} {R : ℕ → ℤ → Prop} (hc : Odd c)
      (hl : Choices m r d (fun j w => R j (2 * w)))
      (hr : Choices m r d (fun j w => R (j + p) (c + 2 * w))) :
      Choices (m + 1) (r + p) (d + p ^ 2) R

theorem Choices.mono {m r d : ℕ} {U R : ℕ → ℤ → Prop} (h : Choices m r d U)
    (sub : ∀ j w, U j w → R j w) : Choices m r d R :=
  Choices.map 0 h (fun j w hv => by rw [zero_add]; exact sub j w hv)

private def Estimate (m r d : ℕ) (R : ℕ → ℤ → Prop) (ρ t : ℝ) (b : ℤ) : Prop :=
  ∀ (e : ℤ) (A : ℝ), 0 ≤ A →
    ∀ X : Finset ℕ, X ⊆ range (2 ^ m) → ∀ F : ℕ → ℝ, (∀ y < 2 ^ m, 0 ≤ F y) →
    (∀ x ∈ X, ∀ y : ℕ, y < 2 ^ m → ∀ j ≤ r, ∀ w : ℤ, R j w →
      w ≡ b * ((y : ℤ) - x) + e [ZMOD (2 : ℤ) ^ m] → A * exp (-t * j) ≤ F y) →
    volume m X ^ ρ * (A * exp (-((1 - ρ) * d * t ^ 2 / (8 * ρ)))) ≤ avg m F

private theorem moment {m r d : ℕ} {R : ℕ → ℤ → Prop} {ρ t : ℝ} {b : ℤ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ht : 0 ≤ t) (hb : Odd b)
    (hc : Choices m r d R) : Estimate m r d R ρ t b := by
  induction hc with
  | done h =>
    intro e A _ X hX F hF hm
    by_cases hn : X.Nonempty
    · obtain ⟨x, hx⟩ := hn
      have hs : X = {0} := by
        have hx' : x = 0 := by simpa using hX hx
        subst x
        ext i
        rw [mem_singleton]
        exact ⟨fun hi => by simpa using hX hi, fun hi => hi.symm ▸ hx⟩
      have hh := hm _ hx 0 (by simp) 0 le_rfl 0 h (by simp [Int.ModEq])
      simpa [volume, avg, hs] using hh
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simpa [volume, avg, Real.zero_rpow hρ.ne'] using hF 0 (by simp)
  | @map m r d U R a _ sub ih =>
    intro e A hA X hX F hF hm
    refine ih (e-a) A hA X hX F hF ?_
    intro x hx y hy j hj w hw he
    refine hm x hx y hy j hj (a+w) (sub j w hw) ?_
    have hh := he.add_left a
    rwa [show a + (b * ((y : ℤ) - x) + (e-a)) = b * ((y : ℤ) - x) + e by ring] at hh
  | @bit m r d p c R hc _ _ left right =>
    intro e A hA X hX F hF hm
    let C := A * exp (-((1 - ρ) * d * t ^ 2 / (8 * ρ)))
    let a := fun i => volume m (branch m X i) ^ ρ * C
    let U := fun j => avg m (fun y => F (2 * y + j))
    have hC : 0 ≤ C := mul_nonneg hA (exp_pos _).le
    have ha : ∀ i, 0 ≤ a i := fun i => mul_nonneg
      (Real.rpow_nonneg (by unfold volume; positivity) _) hC
    have aux : ((a 0 ^ (1 / ρ) + a 1 ^ (1 / ρ)) / 2) ^ ρ *
        exp (-((1 - ρ) * (t * p) ^ 2 / (8 * ρ))) ≤ (U 0 + U 1) / 2 := by
      apply match_pair hρ hρ₁ (by positivity) hb hc e a U ha
      · intro i _ j hj h
        let l := (b * ((j : ℤ) - i) + e) / 2
        have hd : b * ((j : ℤ) - i) + e = 0 + 2 * l := by unfold l; omega
        refine left l A hA (branch m X i) (filter_subset _ _) _
          (fun y hy => hF _ (bit_lt hy hj)) ?_
        intro x hx y hy k hk w hw he
        have h' := lift_move hd he
        rw [zero_add] at h'
        exact hm _ (mem_filter.mp hx).2 _ (bit_lt hy hj) k (by omega) _ hw h'
      · intro i _ j hj h
        let l := (b * ((j : ℤ) - i) + e - c) / 2
        have hd : b * ((j : ℤ) - i) + e = c + 2 * l := by unfold l; omega
        have hh := right l (A * exp (-(t * p))) (by positivity) (branch m X i)
          (filter_subset _ _) (fun y => F (2 * y + j)) (fun y hy => hF _ (bit_lt hy hj))
        have hv : ∀ x ∈ branch m X i, ∀ y : ℕ, y < 2 ^ m → ∀ k ≤ r, ∀ w : ℤ,
            R (k + p) (c + 2 * w) →
            w ≡ b * ((y : ℤ) - x) + l [ZMOD (2 : ℤ) ^ m] →
            A * exp (-(t * p)) * exp (-t * k) ≤ F (2 * y + j) := by
          intro x hx y hy k hk w hw he
          rw [mul_assoc, ← exp_add, show -(t * p) + -t * k = -t * ((k+p : ℕ) : ℝ) by
            push_cast; ring]
          exact hm _ (mem_filter.mp hx).2 _ (bit_lt hy hj) (k+p) (by omega) _ hw
            (lift_move hd he)
        unfold U a C
        convert hh hv using 1
        ring
    have hsq (i : ℕ) :
        a i ^ (1 / ρ) = volume m (branch m X i) * C ^ (1 / ρ) := by
      have hv : 0 ≤ volume m (branch m X i) := by unfold volume; positivity
      unfold a
      rw [Real.mul_rpow (by positivity) hC, ← Real.rpow_mul hv,
        show ρ * (1 / ρ) = 1 by field_simp, Real.rpow_one]
    have hs : (a 0 ^ (1 / ρ) + a 1 ^ (1 / ρ)) / 2 =
        volume (m + 1) X * C ^ (1 / ρ) := by
      rw [hsq, hsq, branch_vol hX]
      ring
    have hv : 0 ≤ volume (m + 1) X := by unfold volume; positivity
    rw [hs, Real.mul_rpow hv (by positivity), ← Real.rpow_mul hC,
      show (1 / ρ) * ρ = 1 by field_simp, Real.rpow_one] at aux
    rw [avg_succ, show -((1 - ρ) * ((d + p ^ 2 : ℕ) : ℝ) * t ^ 2 / (8 * ρ)) =
        -((1 - ρ) * d * t ^ 2 / (8 * ρ)) + -((1 - ρ) * (t * p) ^ 2 / (8 * ρ))
          by push_cast; ring, exp_add]
    unfold C U at aux
    convert aux using 1
    ring

theorem choices_lower {m r d : ℕ} {R : ℕ → ℤ → Prop} {ρ t : ℝ} {b : ℤ}
    {X : Finset ℕ} {F : ℕ → ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ht : 0 ≤ t) (hb : Odd b)
    (hc : Choices m r d R) (hX : X ⊆ range (2 ^ m)) (hF : ∀ y < 2 ^ m, 0 ≤ F y)
    (hm : ∀ x ∈ X, ∀ y : ℕ, y < 2 ^ m → ∀ j ≤ r, ∀ w : ℤ, R j w →
      w ≡ b * ((y : ℤ) - x) [ZMOD (2 : ℤ) ^ m] → exp (-t * j) ≤ F y) :
    volume m X ^ ρ * exp (-((1 - ρ) * d * t ^ 2 / (8 * ρ))) ≤
      (∑ y ∈ range (2 ^ m), F y) / 2 ^ m := by
  have h := moment hρ hρ₁ ht hb hc 0 1 zero_le_one X hX F hF
    (by simpa only [one_mul, add_zero] using hm)
  simpa only [one_mul, avg] using h

end FourRoute.Wide
end
