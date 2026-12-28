module

public import ScoreFlow

/-!
# A pointwise family of shorter receiver tests

The parameter m counts new trits above 2044. Each certificate
works for every lift of a single specified address. Truncate the
last penalty at m if it asks for more trits than are supplied.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Score

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

set_option exponentiation.threshold 2500
set_option maxRecDepth 8192
attribute [local irreducible] family fine mass

variable {A : Finset BWord} {α : BWord → ℝ} {t z m n : ℕ}

noncomputable def test (A : Finset BWord) (α : BWord → ℝ) (t m : ℕ) :=
  mass A α t m - 0.19 * (0.217702461085 * mass A α t 0 +
    0.196355326703 * mass A α t 112 + 0.190096599398 * mass A α t (min 232 m))

noncomputable def price (m : ℕ) := 5.765 + 51.136 * Relax.Account.V m

def Pass (m z : ℕ) : Prop :=
  ∃ (A : Finset BWord) (α : BWord → ℝ), Seed A ∧ (∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) ∧
    price m ≤ test A α z m

def Full (t : ℕ) : Prop :=
  ∃ (A : Finset BWord) (α : BWord → ℝ), Seed A ∧ (∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) ∧
    5.765 ≤ test A α t 356

private theorem variation_mono (h : m ≤ n) : Relax.Account.V n ≤ Relax.Account.V m := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold Relax.Account.val
  rw [Relax.Account.total_eq,Relax.Account.total_eq]
  apply Nat.add_le_add_left
  refine sum_le_sum fun i _ => ?_
  unfold Relax.Account.level
  split_ifs <;> omega

theorem precise (hA : Seed A) (α : BWord → ℝ) (hm : m ≤ 356) (hn : n ≤ m)
    (he : t % 3^(m+2044) = z) : mass A α z n = mass A α t n := by
  rw [projected hA α z (hn.trans hm),projected hA α t (hn.trans hm)]
  apply through_fixed (by omega : m+2044 ≤ 2400)
    (proj_finer (by omega : n+2044 ≤ m+2044) _)
  rw [residueReduction_natCast,residueReduction_natCast,← he]
  exact ZMod.natCast_mod _ _

theorem test_precise (hA : Seed A) (α : BWord → ℝ) (hl : 112 ≤ m) (hm : m ≤ 356)
    (he : t % 3^(m+2044) = z) : test A α z m = test A α t m := by
  rw [test,test,precise hA α hm le_rfl he,precise hA α hm (Nat.zero_le m) he,
    precise hA α hm hl he,precise hA α hm (min_le_right 232 m) he]

theorem short (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (ht : 1 ≤ t)
    (hl : 112 ≤ m) (hm : m ≤ 356) (hs : price m ≤ test A α t m) :
    5.765 ≤ test A α t 356 := by
  have h := loss hA hα ht hm (by omega) le_rfl
  unfold price test at hs
  rw [test,show min 232 356 = 232 by decide]
  rcases le_total 232 m with he | he
  · rw [min_eq_left he] at hs
    linarith only [h,hs]
  rw [min_eq_right he] at hs
  have h' := loss hA hα ht (by decide : 232 ≤ 356) (by decide) le_rfl
  linarith only [h,h',hs,variation_mono he]

theorem Pass.full (h : Pass m z) (ht : 1 ≤ t) (hl : 112 ≤ m) (hm : m ≤ 356)
    (he : t % 3^(m+2044) = z) : Full t := by
  obtain ⟨A,α,hA,hα,hp⟩ := h
  rw [test_precise hA α hl hm he] at hp
  exact ⟨A,α,hA,hα,short hA hα ht hl hm hp⟩

private theorem bound {a : ℕ}
    (h : 51136 * Relax.Account.val m ≤ (a - 5765) * 2 ^ 48) (ha : 5765 ≤ a) :
    price m ≤ (a : ℝ) / 1000 := by
  have hh : 51136 * (Relax.Account.val m : ℝ) ≤ (↑(a - 5765 : ℕ) : ℝ) * 2 ^ 48 := by
    exact_mod_cast h
  rw [Nat.cast_sub ha] at hh
  unfold price Relax.Account.V
  push_cast at hh
  linarith only [hh]

theorem prices :
    price 200 ≤ 11.479 ∧ price 232 ≤ 9.293 ∧ price 256 ≤ 8.259 ∧
      price 300 ≤ 7.218 ∧ price 320 ≤ 6.908 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (bound (a := 11479) (m := 200) (by decide +kernel) (by decide)).trans (by norm_num)
  · exact (bound (a := 9293) (m := 232) (by decide +kernel) (by decide)).trans (by norm_num)
  · exact (bound (a := 8259) (m := 256) (by decide +kernel) (by decide)).trans (by norm_num)
  · exact (bound (a := 7218) (m := 300) (by decide +kernel) (by decide)).trans (by norm_num)
  · exact (bound (a := 6908) (m := 320) (by decide +kernel) (by decide)).trans (by norm_num)

#print axioms precise
#print axioms Pass.full
#print axioms prices

end CollatzLocal.Narrow.Fourth.Score
end
