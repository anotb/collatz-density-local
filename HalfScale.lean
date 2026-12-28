module

public import HalfFlow
import all Level.Five.GateNarrowRelaxFinish

/-!
# Comparison with the unstopped family

None of the first 125 blocks can cross in the K4 range. Across the
next four comparisons the difference between the stopped and unstopped
totals is small. Removing branches can only reduce the complementary
test on active parents. That suffices to transport a single fixed mark.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Half

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

set_option maxRecDepth 8192
attribute [local irreducible] family

variable {A : Finset BWord} {α β : BWord → ℝ} {N i j t : ℕ} {u v : BWord}

theorem State.variation (h : State A β t) (hl : 125 ≤ i) (hu : i ≤ 144) :
    |total A β t i - total A β t 125| ≤ Ledger.scalar i * total A β t 144 := by
  induction i, hl using Nat.le_induction with
  | base =>
    rw [Ledger.scalar, Ledger.endpoints.2.2.2.1,Nat.cast_zero,zero_div,zero_mul,
      sub_self,abs_zero]
  | succ i hi ih =>
    have hs := Relax.step checked_profile h.laws.seed h.laws.weighted h.laws.positive hu
    rw [(Relax.Scalar.later (by omega : 67 ≤ i)).1,
      (Relax.Scalar.later (by omega : 67 ≤ i)).2, ForecastPower.fixed_eq (Or.inr (by omega))] at hs
    have hn : 0 ≤ ForecastPower.coeff i := by unfold ForecastPower.coeff; positivity
    have h₀ := Smooth.relative (c := Ledger.scalar (i+1) - Ledger.scalar i)
      h.floor (h.parent hi (by omega)) hn (forecastF_nonneg i)
      (by linarith only [Ledger.scalar_debit hi hu])
    exact (abs_sub_le _ (total A β t i) _).trans
      ((add_le_add (hs.trans h₀) (ih (by omega))).trans_eq (by ring))

theorem State.scale (h : State A β t) :
    |total A β t 144 - total A β t 125| ≤ 0.002 * total A β t 144 ∧
    |total A β t 129 - total A β t 125| ≤ 0.00075 * total A β t 144 := by
  have h₁ : Ledger.scalar 144 ≤ 0.002 := by
    have hp : (Ledger.past 144 : ℝ) ≤ 2000000000 := by exact_mod_cast Ledger.endpoints.2.2.2.2.2
    unfold Ledger.scalar
    linarith only [hp]
  have h₂ : Ledger.scalar 129 ≤ 0.00075 := by
    have hp : (Ledger.past 129 : ℝ) ≤ 750000000 := by exact_mod_cast Ledger.endpoints.2.2.2.2.1
    unfold Ledger.scalar
    linarith only [hp]
  have hn : 0 ≤ total A β t 144 := by linarith only [h.floor]
  exact ⟨(h.variation (by decide : 125 ≤ 144) le_rfl).trans (mul_le_mul_of_nonneg_right h₁ hn),
    (h.variation (by decide : 125 ≤ 129) (by decide)).trans (mul_le_mul_of_nonneg_right h₂ hn)⟩

private theorem excluded : ∀ i < 125, ¬ Book.reachable 129 i := by decide +kernel

private theorem earlier_equal (a : Book.Date N t j) (hl : 129 ≤ j) (hA : Seed A)
    (hi : i < 125) (hu : u ∈ family A i) (hv : v ∈ block i u.length) :
    Book.stopped A α N t (u ++ v) = Book.stopped A α N t u := by
  by_contra hn
  have hc := a.earlier hA (by omega) hu hv hn
  apply excluded i hi
  exact (Nat.mul_le_mul_left 415 (Nat.sub_le_sub_right
    (d_le (by omega : 129+3 ≤ j+3) (by have := a.index;omega)) 1)).trans hc

private theorem start_equal (a : Book.Date N t j) (hl : 129 ≤ j) (hA : Seed A)
    (hi : i ≤ 125) (hu : u ∈ family A i) :
    Book.stopped A α N t u = extendWeight A α u := by
  induction i generalizing u with
  | zero =>
    rw [family] at hu
    rw [Book.stopped_seed hA a.level α u hu,extendWeight_eq hA α hu (List.prefix_refl _)]
  | succ i ih =>
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_family.mp hu
    rw [earlier_equal a hl hA hi hv hw,extendWeight_inherited hA α i (by omega) v hv w hw,
      ih (by omega) hv]

theorem equal_total (a : Book.Date N t j) (hl : 129 ≤ j) (hA : Seed A) (α : BWord → ℝ) :
    total A (Book.stopped A α N t) t 125 = total A (extendWeight A α) t 125 := by
  have he : booked A (Book.stopped A α N t) t 125 = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    rw [earlier_equal a hl hA (mem_range.mp hi) hu hv, sub_self,zero_mul,zero_mul]
  rw [total,total,he,booked_zero (extendWeight_inherited hA α) _ (by decide)]
  refine congrArg (· + 0) (sum_congr rfl fun u hu => ?_)
  rw [start_equal a hl hA (le_refl 125) hu]

theorem clock_difference {F : ℕ → ℝ} (hf : ForecastTest F)
    (he : ∀ u ∈ family A 129, β u ≤ α u) (t : ℕ) :
    total A β t 129 - Active.clock A β t 129 F ≤
    total A α t 129 - Active.clock A α t 129 F := by
  let G (S : ℕ) := 1 - F S
  have hg : ForecastTest G :=
    fun S => ⟨sub_nonneg.mpr (hf S).2,sub_le_self _ (hf S).1⟩
  have hs (S : ℕ) : F S + G S = 1 := by unfold G;ring
  have hmark : Active.mark A β t 129 G ≤ Active.mark A α t 129 G := by
    rw [mark_as_branches,mark_as_branches]
    exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (he u hu) Active.scale_pos.le) (branch_nonneg hg _ _ _)
  have h₁ := mark_complement A α t (by decide : 30 ≤ 129) hf hg hs
  have h₂ := mark_complement A β t (by decide : 30 ≤ 129) hf hg hs
  unfold total Active.clock
  linarith only [hmark,h₁,h₂]

#print axioms State.scale
#print axioms equal_total
#print axioms clock_difference

end CollatzLocal.Narrow.Fourth.Half
end
