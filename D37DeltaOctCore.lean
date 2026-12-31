module
public import D37DeltaOctType
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring

/-! The triangle inequality on eight labels, and a single exceptional edge. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
open Finset

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem tri : ∀ i < 8, ∀ j < 8, ∀ k < 8,
    small (delta i k) ≤ small (delta i j) + small (delta j k) := by decide +kernel

theorem diagonal : ∀ i < 8, small (delta i i) = 0 := by decide +kernel

theorem different {i j k l : ℕ} (hi : i < 8) (hj : j < 8) (hk : k < 8) (hl : l < 8)
    (hij : delta i j = 3) (hkl : delta k l = 3)
    (hne : k ≠ i ∨ l ≠ j) : delta i l ≠ 3 ∧ delta k j ≠ 3 := by
  unfold delta at *
  omega

theorem ends : ∀ i < 8, ∀ j < 8, delta i j = 3 →
    ∃ p < 8, ∃ q < 8, i ≠ p ∧ i ≠ q ∧ j ≠ p ∧ j ≠ q ∧ p ≠ q ∧
      delta i p = 1 ∧ delta p j = 2 ∧ delta i q = 2 ∧ delta q j = 1 := by
  intro i hi j hj he
  refine ⟨(i+1)%8, Nat.mod_lt _ (by decide), (i+2)%8, Nat.mod_lt _ (by decide), ?_⟩
  unfold delta at *
  omega

theorem both {u v : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i < 8, ∀ j < 8, u i - v j ≤ (small (delta i j) : ℝ)*a) :
    ∃ w : ℕ → ℝ, (∀ i < 8, u i ≤ w i) ∧ (∀ i < 8, w i ≤ v i) ∧
      ∀ i < 8, ∀ j < 8, w i - w j ≤ (small (delta i j) : ℝ)*a := by
  have hh (j : ℕ) : ∃ k ∈ range 8, ∀ i ∈ range 8,
      u i - (small (delta i j) : ℝ)*a ≤ u k - (small (delta k j) : ℝ)*a :=
    exists_max_image (range 8) (fun i => u i - (small (delta i j) : ℝ)*a)
      ⟨0, by simp⟩
  choose k hk hm using hh
  let w (j : ℕ) := u (k j) - (small (delta (k j) j) : ℝ)*a
  refine ⟨w,?_,?_,?_⟩
  · intro i hi
    have h₁ := hm i i (mem_range.mpr hi)
    rw [diagonal i hi,Nat.cast_zero,zero_mul,sub_zero] at h₁
    exact h₁
  · intro i hi
    unfold w
    linarith only [h (k i) (mem_range.mp (hk i)) i hi]
  intro i hi j hj
  have ht : (small (delta (k i) j) : ℝ) ≤ small (delta (k i) i) + (small (delta i j) : ℝ) :=
    by exact_mod_cast tri (k i) (mem_range.mp (hk i)) i hi j hj
  unfold w
  linarith only [hm j (k i) (hk i),mul_le_mul_of_nonneg_right ht ha]

theorem small_le (r : ℕ) : small r ≤ 2 := by
  unfold small
  split_ifs <;> decide

theorem adjust {u v : ℕ → ℝ} {a t : ℝ} {i j : ℕ} (ha : 0 ≤ a)
    (h : ∀ k < 8, ∀ l < 8, u k - v l ≤ (cost (delta k l) : ℝ)*a)
    (hi : i < 8) (hj : j < 8) (hij : delta i j = 3)
    (hb : v j < u i - 2*a) (ht : t ∈ Set.Icc (v j) (u i - 2*a)) :
    ∃ w : ℕ → ℝ, (∀ k < 8, k ≠ i → u k ≤ w k) ∧ (∀ l < 8, l ≠ j → w l ≤ v l) ∧
      t + 2*a ≤ w i ∧ w j ≤ t ∧
      ∀ k < 8, ∀ l < 8, w k - w l ≤ (small (delta k l) : ℝ)*a := by
  let x (k : ℕ) := if k = i then t + 2*a else u k
  let y (l : ℕ) := if l = j then t else v l
  have hx (k : ℕ) : x k ≤ u k := by
    by_cases e : k = i
    · subst k
      simp only [x,ite_true]
      linarith only [ht.2]
    simp [x,e]
  have hy (l : ℕ) : v l ≤ y l := by
    by_cases e : l = j
    · subst l
      simpa only [y,ite_true] using ht.1
    simp [y,e]
  have ht' (k : ℕ) (hk : k < 8) (l : ℕ) (hl : l < 8) :
      x k - y l ≤ (small (delta k l) : ℝ)*a := by
    by_cases e : delta k l = 3
    · by_cases he : k = i ∧ l = j
      · obtain ⟨rfl,rfl⟩ := he
        simp [x,y,e,small]
      obtain ⟨e₁,e₂⟩ := different hi hj hk hl hij e (by tauto)
      have aux (r : ℕ) (hr : r ≠ 3) : (cost r : ℝ)*a ≤ 2*a := by
        simp only [cost,ite_eq_right hr]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast small_le r) ha
      have hl' := (h i hi l hl).trans (aux _ e₁)
      have hk' := (h k hk j hj).trans (aux _ e₂)
      rw [e,show small 3 = 2 by decide]
      push_cast
      linarith only [hb,hl',hk',hx k,hy l]
    have hc := h k hk l hl
    rw [cost,ite_eq_right e] at hc
    linarith only [hx k,hy l,hc]
  obtain ⟨w,hu,hv,hw⟩ := both ha ht'
  refine ⟨w,?_,?_,by simpa only [x,ite_true] using hu i hi,by simpa only [y,ite_true] using hv j hj,hw⟩
  · intro k hk e
    simpa only [x,ite_eq_right e] using hu k hk
  intro k hk e
  simpa only [y,ite_eq_right e] using hv k hk

#print axioms adjust
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
end
end
