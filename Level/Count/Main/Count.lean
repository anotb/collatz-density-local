module

public import Level.Five.ClockWord

/-!
# Reading both clocks at a receiver of either parity

Each binary word ends in a one. Its source is odd, and its accelerated
orbit reaches the odd part of the receiver at the stated odd count.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset Five CollatzPosDens.Level.FixedTime

/-- The mass and support required from the terminal visit estimate. -/
def VisitPack (N t : ℕ) : Prop :=
  ∃ V : Finset BWord, 3 / 2 ^ (266 : ℕ) ≤ ∑ v ∈ V, (bwt v : ℝ) ∧
    ∀ v ∈ V, BValid (t : ℚ) v ∧ v.getLast? = some true ∧ (boff v : ℝ) ≤ 1 ∧
      (t : ℝ) < (bwt v : ℝ) * N ∧ (bwt v : ℝ) * N ≤ 2.5 * t ∧
      2 * (ones v : ℝ) - v.length ≤ 70499

/-- A receiver may be even, including when the last inverse step was a doubling. -/
structure Timed (t : ℕ) : Prop where
  large : 1024 ≤ t
  simple : ¬ TPeriodic t
  clocks : ∃ r k : ℕ, collatzAccel^[r] (oddPart t) = 1 ∧ collatz^[k] t = 1 ∧
    (k : ℝ) ≤ Real.logb 2 t + 3 * (r : ℝ) ∧
    70500 + 0.416 * (r : ℝ) ≤ 0.861 * Real.logb 2 t

variable {N t n : ℕ}

theorem timed_budget {P τ : ℝ} {r D B : ℕ}
    (hp : 0 ≤ P) (ht : 0 ≤ τ)
    (h : 70500 + 0.416 * (r : ℝ) ≤ 0.861 * τ)
    (hu : 2 * (D : ℝ) - (B : ℝ) ≤ 70499) :
    ClockBudget P τ r ((D : ℝ) - (B : ℝ)/2) := by
  have h₁ := mul_le_mul_of_nonneg_right clockGamma_bounds.2.le (Nat.cast_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_right clockGamma_bounds.2.le ht
  have hm : max ((D : ℝ) - (B : ℝ) / 2) 0 ≤ 70499 / 2 :=
    max_le (by linarith only [hu]) (by norm_num)
  unfold ClockBudget
  linarith only [hm, h₁, h₂, h, hp, ht]

theorem visit_mem {v : BWord} (h : Timed t) (hN : 3 * t ≤ N)
    (hv : BValid (t : ℚ) v) (hl : v.getLast? = some true)
    (hoff : (boff v : ℝ) ≤ 1)
    (hmin : (t : ℝ) < (bwt v : ℝ) * N) (hmax : (bwt v : ℝ) * N ≤ 2.5 * t)
    (hex : 2 * (ones v : ℝ) - v.length ≤ 70499) :
    clockSrc t v ∈ clockBand N := by
  have ht := h.large
  have ht0 : 0 < t := by omega
  have hs := clockSrc_eq ht0 hv
  have hn := odd_of_bsrc ht0 hl hs
  have ha := affine_identity v (t : ℚ)
  rw [hs] at ha
  have he := congrArg (fun a : ℚ => (a : ℝ)) ha
  push_cast at he
  have hw : 0 < (bwt v : ℝ) := by exact_mod_cast bwt_pos v
  have hb : 0 ≤ (boff v : ℝ) := by exact_mod_cast boff_nonneg v
  have htR : (1024 : ℝ) ≤ t := by exact_mod_cast ht
  have lo : N < 3 * clockSrc t v := by
    have : (N : ℝ) < 3 * clockSrc t v := by
      apply (mul_lt_mul_iff_of_pos_left hw).mp
      linarith only [he,hmax,hoff,htR]
    exact_mod_cast this
  have hi : clockSrc t v < N := by
    have : (clockSrc t v : ℝ) < N := by
      apply (mul_lt_mul_iff_of_pos_left hw).mp
      linarith only [he,hmin,hb]
    exact_mod_cast this
  have hid : (clockSrc t v : ℝ) * 3 ^ ones v =
      ((t : ℝ) - (boff v : ℝ)) * 2 ^ v.length := by
    rw [bwt] at he
    push_cast at he
    field_simp at he
    linarith only [he]
  have hp : 0 ≤ Real.logb 2 ((clockSrc t v : ℝ) / t) :=
    Real.logb_nonneg (by norm_num)
      ((one_le_div (by exact_mod_cast ht0 : (0 : ℝ) < t)).2 (by exact_mod_cast
        (by omega : t ≤ clockSrc t v)))
  have ht' : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num)
    (by exact_mod_cast ht0 : (1 : ℝ) ≤ t)
  obtain ⟨r,k,ha',ho,hk,hb'⟩ := h.clocks
  obtain ⟨acc,ord⟩ := clock_inequalities hn.pos ht0
    (clock_length hn.pos (by omega : 2 ≤ t) hoff hid) hk (timed_budget hp ht' hb' hex)
  refine mem_filter.mpr ⟨mem_range.mpr hi,lo,hn,⟨_,Nat.le_floor ord,?_⟩,
    ⟨_,Nat.le_floor acc,?_⟩⟩
  · rw [add_comm, Function.iterate_add_apply, collatz_iterate_of_bsrc ht0 hs, ho]
  · rw [add_comm, Function.iterate_add_apply, collatzAccel_iterate_aux v ht0 hl hs, ha']

end CollatzLocal.Narrow
end
