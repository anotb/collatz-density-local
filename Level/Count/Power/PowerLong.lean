module

public import Level.Five.PrefixCrestFinal

/-!
# Unmarked comparison beyond the finite skip range

On the retained counts the power law grows no faster than the marked
comparison, since at least 515 trits remain. On the other counts use
the marked estimate directly. The loss of a factor 200 applies only
to the old discarded mass, which is less than 0.0005.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open CollatzPosDens Five Five.Marked
noncomputable section

variable {s u : ℕ} {x : ResidueGroup s} {a : ℤ} {A : ℝ}

def unmarked : ℕ → ℂ := fun _ => 1

theorem unmarked_bounded : Bounded unmarked := by
  intro n
  simp [unmarked]

theorem unmarked_price {i : ℕ} (k : ℕ) (hi : i < s) :
    price s k i x unmarked =
      ‖refLawDft (s-i) (residueReduction (Nat.sub_le s i) (x * 2⁻¹ ^ k))‖ := by
  rw [price, ite_eq_left hi, continuation_eq hi.le, ← dft_one]
  rfl

structure PowerPivot (s : ℕ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  upper : A ≤ 200 * Weight.P s
  live : ∀ d, 515 ≤ d → d ≤ s → ∀ y : ResidueGroup d, IsUnit y →
    A * ‖refLawDft d y‖ ≤ Weight.P s / Weight.P d

theorem PowerPivot.live_price (p : PowerPivot s A) (hx : IsUnit x)
    (k i : ℕ) (hd : 515 ≤ s-i) :
    A * price s k i x unmarked ≤ Weight.P s / Weight.P (s-i) := by
  rw [unmarked_price k (by omega : i < s)]
  exact p.live _ hd (Nat.sub_le s i) _ ((unit_shift hx k).map _)

theorem PowerPivot.raw_price (p : PowerPivot s A) (hx : IsUnit x) (k i : ℕ) :
    A * price s k i x unmarked ≤ 200 * Weight.P (4+i) := by
  rcases le_or_gt 4 (s-i) with hd | hd
  · have h := (inverse_bound hd).price_le (by omega : i < s) k hx unmarked_bounded
    refine (mul_le_mul p.upper h (price_nonneg ..)
      (mul_pos (by norm_num) (Weight.P_pos _)).le).trans ?_
    rw [mul_assoc, ← div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (Weight.raw_ratio hd) (by norm_num)
  refine (mul_le_of_le_one_right p.nonneg
    (unmarked_bounded.price_le_one s k i x)).trans (p.upper.trans ?_)
  exact mul_le_mul_of_nonneg_left (Weight.P_mono (by omega)) (by norm_num)

open LongSkip in
theorem PowerPivot.long (p : PowerPivot s A) (hu : 6000 ≤ u)
    (hy : 200 * (u+1) < 317*s) (hx : IsUnit x) (he : x = 2^u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2^(u+1)*|a| ≤ (3 : ℤ)^s) :
    A * ‖refLawDft s x‖ < 1 := by
  have hys : (u : ℝ) / 1.585 ≤ s := by
    rw [scale_eq, div_le_iff₀ (by norm_num), mul_comm (s : ℝ)]
    exact_mod_cast (show 200 * u ≤ 317 * s by omega)
  have hleft (j : ℕ) (hj : j ∈ keep u) : 515 ≤ s-j := by
    have huh : (6000 : ℝ) ≤ u := by exact_mod_cast hu
    rw [scale_eq] at hys
    change (j : ℝ) ≤ 0.545 * u at hj
    have hd : (515 : ℝ) + j ≤ s := by linarith only [huh,hys,hj]
    have : 515 + j ≤ s := by exact_mod_cast hd
    omega
  have hT (j : ℕ) (_ : j ≤ k u + M u) (hj : j ∈ keep u) : j < s := by
    have := hleft j hj
    omega
  rw [← dft_one]
  refine lt_of_le_of_lt (block_constant (r := r u) (LongSkip.length u) (M_min hu) (r_min u)
    (period hu) (r_gap hu) he ha hb unmarked_bounded p.nonneg hT
    (fun j => 200 * LongSkip.off u j)
    (fun j _ => mul_nonneg (by norm_num) (off_nonneg u j)) ?_ (c_pos u).le ?_) ?_
  · intro j _ hj
    have hhi : 0.545 * (u : ℝ) < j := lt_of_not_ge hj
    rw [LongSkip.off, ite_eq_left hhi]
    exact p.raw_price hx _ _
  · intro j _ hj
    exact (p.live_price hx _ _ (hleft j hj)).trans
      (Weight.retained hys (show (j : ℝ) ≤ 0.545 * u from hj)
        ((by decide : 4 ≤ 515).trans (hleft j hj)))
  rw [avg_mul]
  linarith only [retained hu, omitted hu]

end
end CollatzLocal.Narrow
end
