module

public import D37ClipTypes
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip

open Finset Real

open Gauss CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold

theorem rotate_bij (m c : ℕ) :
    Set.BijOn (fun x => (x+c) % 2^m) ↑(range (2^m)) ↑(range (2^m)) := by
  have maps : Set.MapsTo (fun x : ℕ => (x+c) % 2^m) ↑(range (2^m)) ↑(range (2^m)) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  apply ((range (2^m)).finite_toSet.injOn_iff_bijOn_of_mapsTo maps).mp
  intro x hx y hy h
  have he : x+c ≡ y+c [MOD 2^m] := h
  exact (he.add_right_cancel' c).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)

theorem thin {s t : ℝ} {m k : ℕ} (hs : s ≤ t) (h : Radius m k t) : Radius m k s :=
  fun q hq => (h q hq).weaken ⟨0, mem_range.mpr (by positivity)⟩
    (fun p _ => shift_le hs p)

theorem row_diag (m k q x : ℕ) : Row m k q x x := by
  have hz : ∀ n : ℕ, numerator (List.replicate n false) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,numerator,ih]
  have hw : ∀ n : ℕ, ones (List.replicate n false) = 0 := by
    intro n
    unfold ones
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.count_cons_of_ne (by decide : false ≠ true),ih]
  refine ⟨List.replicate m false,List.length_replicate,?_,?_⟩
  · rw [hw]
    exact Nat.zero_le _
  · rw [hz,mul_zero,add_zero]

theorem baseline {m k : ℕ} {t : ℝ} (h : k = 0 ∨ m = 0)
    (h0 : k = 0 → t ≤ 0) : Radius m k t := by
  intro q _ U hu V hv he
  have hsub : U ⊆ V := fun i hi => he i hi i (hu hi) (row_diag _ _ _ _)
  rcases h with h|h
  · apply (shift_le (h0 h) _).trans
    rw [zero_shift]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)
  rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
    positivity
  have eq : U = range (2^m) := by
    apply Subset.antisymm hu
    intro i hi
    have h₁ := mem_range.mp (hu hx)
    have h₂ := mem_range.mp hi
    rw [h,pow_zero] at h₁ h₂
    rwa [show i = x by omega]
  have eq' : V = range (2^m) := Subset.antisymm hv (eq ▸ hsub)
  rw [eq,eq',div_self (by rw [card_range]; positivity),shift_one]

#print axioms rotate_bij
#print axioms thin
#print axioms baseline

end CollatzLocal.Narrow.DensityRoute.Port.Clip
end
end
