module

public import Level.Growth.Realize
import all Level.Five.PriceUpper

/-!
# The cost of the nested binary moves

The number of layers includes the higher prices on the last 210
positions. Keep the geometric ratio until the final numerical comparison.
-/

@[expose] public section
namespace FourRoute.Wide

open Finset Real
open Route.Moment (volume)

/-- For nested sets the final atom and all discounted layers can be paid
by the same geometric factor. The sets may contain points outside the cube. -/
theorem upper {m l : ℕ} {Y : ℕ → Finset ℕ} {t g B : ℝ}
    (hg : 0 ≤ g) (hB : 0 ≤ B) (hs : g / 3 < t)
    (hnest : ∀ k < l, Y k ⊆ Y (k + 1))
    (hv : ∀ k ≤ l, volume m (Y k) ≤ B * exp (g * k / 3)) :
    ∃ F : ℕ → ℝ, (∀ y, 0 ≤ F y) ∧
      (∀ k ≤ l, ∀ y ∈ Y k, exp (-t * k) ≤ F y) ∧
      (∑ y ∈ range (2 ^ m), F y) / 2 ^ m ≤ B * ((1 - exp (-t)) / (1 - exp (g / 3 - t))) := by
  let C := (1 - exp (-t)) / (1 - exp (g / 3 - t))
  let W := fun k : ℕ => B * exp ((g / 3 - t) * k)
  let E := fun k y : ℕ => if y ∈ Y k then exp (-t * k) else 0
  have hd : 0 < 1 - exp (g / 3 - t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hs))
  have hc : 1 ≤ C := by
    unfold C
    rw [le_div_iff₀ hd, one_mul]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith only [hg])) _
  have hr : (1 - exp (-t)) + exp (g / 3 - t) * C ≤ C := by
    have h : C * (1 - exp (g / 3 - t)) = 1 - exp (-t) := div_mul_cancel₀ _ hd.ne'
    linarith only [h]
  have hw (k : ℕ) : 0 ≤ W k := mul_nonneg hB (exp_pos _).le
  have he (k y : ℕ) : 0 ≤ E k y := by
    dsimp [E]
    split <;> positivity
  have hmass (k : ℕ) (hk : k ≤ l) : (∑ y ∈ range (2 ^ m), E k y) / 2 ^ m ≤ W k :=
    layer_mass t k (hv k hk)
  have ht : 0 < t := lt_of_le_of_lt (by positivity) hs
  have ha : 0 ≤ 1 - exp (-t) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  let Good := fun k : ℕ => ∃ F : ℕ → ℝ, (∀ y, 0 ≤ F y) ∧
    (∀ r, k ≤ r → r ≤ l → ∀ y ∈ Y r, exp (-t * r) ≤ F y) ∧
    (∑ y ∈ range (2 ^ m), F y) / 2 ^ m ≤ W k * C
  have hlast : Good l := by
    refine ⟨E l, he l, ?_, (hmass l le_rfl).trans (le_mul_of_one_le_right (hw l) hc)⟩
    intro r hr₁ hr₂ y hy
    obtain rfl := le_antisymm hr₁ hr₂
    simp only [E, ite_eq_left hy, le_refl]
  have hstep (k : ℕ) (hk : k < l) (ih : Good (k + 1)) : Good k := by
    obtain ⟨F, hF, hhit, hsum⟩ := ih
    refine ⟨fun y => F y + (1 - exp (-t)) * E k y,
      fun y => add_nonneg (hF y) (mul_nonneg ha (he k y)), ?_, ?_⟩
    · intro r hkr hrm y hy
      rcases hkr.eq_or_lt with h | h
      · subst r
        have hnext := hhit (k + 1) le_rfl hk y (hnest k hk hy)
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add] at hnext
        simp only [E, ite_eq_left hy]
        linarith only [hnext]
      · exact (hhit r h hrm y hy).trans (le_add_of_nonneg_right (mul_nonneg ha (he k y)))
    · have hsuc : W (k + 1) = W k * exp (g / 3 - t) := by
        dsimp [W]
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_assoc]
      rw [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
      refine (add_le_add hsum (mul_le_mul_of_nonneg_left (hmass k hk.le) ha)).trans ?_
      rw [hsuc]
      linarith only [mul_le_mul_of_nonneg_left hr (hw k)]
  have hzero : Good 0 :=
    Nat.decreasingInduction (motive := fun k _ => Good k) hstep hlast (Nat.zero_le l)
  obtain ⟨F, hF, hhit, hsum⟩ := hzero
  refine ⟨F, hF, fun r hr y hy => hhit r (Nat.zero_le r) hr y hy, ?_⟩
  simpa only [W, C, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] using hsum

/-- After taking logarithms the two lift errors cost at most two millionths. -/
private theorem price_log {d v ρ q p r : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hv : 0.9999997 * exp (-d) ≤ v)
    (h : v ^ ρ * exp (-q) ≤ 1.0000003 * exp (-d + p) * exp r) :
    (1 - ρ) * d ≤ q + p + r + 0.000002 := by
  have low : (-0.000001 : ℝ) ≤ log 0.9999997 := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by norm_num))
    norm_num
  have high : log 1.0000003 ≤ (0.000001 : ℝ) := by
    refine le_trans (log_le_sub_one_of_pos (by norm_num)) ?_
    norm_num
  have hlow : -0.000001 ≤ ρ * log 0.9999997 := by
    linarith only [mul_le_mul_of_nonneg_left low hρ.le, hρ₁]
  have h' := (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hv hρ.le) (exp_pos _).le).trans h
  have hlog := log_le_log (by positivity) h'
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hlog
  simp only [log_exp] at hlog
  linarith only [hlog, hlow, high]

noncomputable def dest (R : ℕ → ℤ → Prop) (m : ℕ) (X : Finset ℕ) (r : ℕ) :
    Finset ℕ := by
  classical
  exact (range (2 ^ m)).filter fun y => ∃ x ∈ X, Hit R m r x y

theorem price_dest {m : ℕ} {X : Finset ℕ} {R : ℕ → ℤ → Prop} {d g ρ t z : ℝ}
    (hc : Choices m (m + 1260) (m + 10080) R)
    (hX : X ⊆ range (2 ^ m)) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 ≤ g)
    (hgap : g < 7 * t) (hz : 1 + g / (7 * t - g) ≤ exp z)
    (hvol : 0.9999997 * exp (-d) ≤ volume m X)
    (hy : ∀ j ≤ m + 1260, volume m (dest R m X j) ≤
      1.0000003 * exp (-d + (21 + (j : ℝ) / 7) * g)) :
    (1 - ρ) * ((m+10080 : ℕ) : ℝ) * t ^ 2 / (8 * ρ) + 21 * g + z + 0.000002 ≥
      (1 - ρ) * d := by
  classical
  let B := 1.0000003 * exp (-d + 21 * g)
  let u := 3 * g / 7
  have hu : 0 ≤ u := by unfold u; positivity
  have hgap' : u / 3 < t := by unfold u; linarith
  have hv (j : ℕ) (hj : j ≤ m + 1260) : volume m (dest R m X j) ≤ B * exp (u * j / 3) := by
    refine (hy j hj).trans_eq ?_
    unfold B u
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hn (j : ℕ) (_ : j < m + 1260) : dest R m X j ⊆ dest R m X (j+1) := by
    intro y h
    unfold dest at h ⊢
    obtain ⟨hy',x,hx,k,hk,hm⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hy',x,hx,k,hk.trans (Nat.le_succ j),hm⟩
  obtain ⟨F, hF, hcost, hU⟩ := upper hu (by unfold B; positivity) hgap' hn hv
  have hb : Odd (-Q) := ⟨-88574, by norm_num [Q]⟩
  have hl := choices_lower hρ hρ₁ (by linarith only [hg, hgap] : 0 ≤ t) hb hc hX
    (fun y _ => hF y) (by
      intro x hx y hy j hj w hw he
      exact hcost j hj y (mem_filter.mpr ⟨mem_range.mpr hy, x, hx, j, le_rfl, w, hw, he⟩))
  have he : u / (3 * t - u) = g / (7 * t - g) := by
    unfold u
    rw [show 3 * t - 3 * g / 7 = 3 * (7 * t - g) / 7 by ring, div_div_div_cancel_right₀
      (by norm_num : (7 : ℝ) ≠ 0), mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]
  have hratio := price_ratio_le hu hgap'
  rw [he] at hratio
  have hB : 0 ≤ B := by unfold B; positivity
  exact price_log hρ hρ₁ hvol (hl.trans (hU.trans
    (mul_le_mul_of_nonneg_left (hratio.trans hz) hB)))

end FourRoute.Wide
end
