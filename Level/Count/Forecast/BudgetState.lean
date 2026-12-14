module

public import Level.Count.Forecast.BudgetCompare
public import Level.Five.ScaleBasic
public import Level.Count.Lift.LiftPad
public import Level.Five.IntervalProduct
import Mathlib.Data.Fintype.BigOperators

/-!
# Failure laws on one ternary digit

The entropy, deficit and initial noise are recorded on the actual
residue group. Disintegrating over thirteen trits leaves a normalized
conditional law on each slice, including slices of zero mass.
-/

@[expose] public section
namespace CollatzLocal.Narrow

abbrev Block.Coord (n : ℕ) := ZMod (3 ^ (n - 1))

namespace Sweep
open Finset Real FourRoute

structure State (G : Finset ℕ) (n e : ℕ) (p : Block.Coord n → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  sum : ∑ x, p x = 1
  miss : ∃ i : ℕ, (i = 1 ∨ i = 2) ∧
    ∀ x, 0 < p x → ¬ Routed G 2400 (n - 2400) e (i + 3 * x.val)

noncomputable def loss {n : ℕ} (p : Block.Coord n → ℝ) : ℝ :=
  65536 * (log (3 ^ (n - 1)) - ent p) / log 2

noncomputable def noise {n : ℕ} (p : Block.Coord n → ℝ) (t : ℕ) : ℝ :=
  65536 * (ent (convolve (FourRoute.Sweep.scaled n t p) (interval 1 (2 ^ t))) - ent p) / log 2

theorem size_next {n : ℕ} (hn : 1 ≤ n) : 3 ^ (n + 13 - 1) = 1594323 * 3 ^ (n - 1) := by
  rw [show n + 13 - 1 = 13 + (n - 1) by omega, pow_add]
  rfl

/-- Encode the low thirteen trits and the remaining cyclic coordinate. -/
noncomputable def pack {n : ℕ} (v : Fin 1594323) (x : Block.Coord n) : Block.Coord (n + 13) :=
  ((v.val + 1594323 * x.val : ℕ) : Block.Coord (n + 13))

theorem pack_val {n : ℕ} (hn : 1 ≤ n) (v : Fin 1594323) (x : Block.Coord n) :
    (pack v x).val = v.val + 1594323 * x.val := by
  refine ZMod.val_natCast_of_lt ?_
  rw [show (3 ^ (n + 13 - 1)) = 1594323 * 3 ^ (n - 1) from size_next hn]
  have := x.val_lt
  have := v.isLt
  omega

theorem pack_bijective {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (fun a : Fin 1594323 × Block.Coord n => pack a.1 a.2) := by
  constructor
  · intro i j he
    have hv := congrArg ZMod.val he
    change (pack i.1 i.2).val = (pack j.1 j.2).val at hv
    rw [pack_val hn, pack_val hn] at hv
    have hi := i.1.isLt
    have hj := j.1.isLt
    exact Prod.ext (Fin.ext (by omega)) (ZMod.val_injective _ (by omega))
  · intro z
    have hz : z.val < 1594323 * 3 ^ (n - 1) := z.val_lt.trans_eq (size_next hn)
    refine ⟨(⟨z.val % 1594323, by omega⟩, ((z.val / 1594323 : ℕ) : Block.Coord n)), ?_⟩
    apply ZMod.val_injective
    rw [pack_val hn]
    change z.val % 1594323 + 1594323 * ((z.val / 1594323 : ℕ) : Block.Coord n).val = z.val
    rw [ZMod.val_natCast_of_lt (show z.val / 1594323 < 3 ^ (n - 1) by omega)]
    exact Nat.mod_add_div _ _

private theorem sum_prod_bijection {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (g : α → β → γ) (hg : Function.Bijective (fun a : α × β => g a.1 a.2)) (f : γ → ℝ) :
    (∑ z, f z) = ∑ v : α, ∑ x : β, f (g v x) := by
  let e := Equiv.ofBijective _ hg
  have h := Equiv.sum_comp e f
  rw [Fintype.sum_prod_type] at h
  exact h.symm

theorem sum_pack {n : ℕ} (hn : 1 ≤ n) (f : Block.Coord (n + 13) → ℝ) :
    (∑ z, f z) = ∑ v : Fin 1594323, ∑ x : Block.Coord n, f (pack v x) :=
  sum_prod_bijection (pack (n := n)) (pack_bijective hn) f

section
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

private theorem ent_parts (f : α → β → γ) (splitSum : ∀ q : γ → ℝ,
    (∑ z, q z) = ∑ v, ∑ x, q (f v x))
    {p : γ → ℝ} {w : α → ℝ} {A : α → β → ℝ}
    (hs : ∀ v, ∑ x, A v x = 1) (he : ∀ v x, p (f v x) = w v * A v x) :
    ent p = ent w + ∑ v, w v * ent (A v) := by
  unfold ent
  rw [splitSum (fun z => negMulLog (p z)), ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [he]
  have h := ent_scale (w v) (A v)
  rw [hs, one_mul] at h
  exact h

private theorem disintegrate [Nonempty α] [Zero β] (f : α → β → γ)
    (splitSum : ∀ q : γ → ℝ, (∑ z, q z) = ∑ v, ∑ x, q (f v x))
    {p : γ → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    ∃ (w : α → ℝ) (A : α → β → ℝ),
      (∀ v, 0 ≤ w v) ∧ (∑ v, w v = 1) ∧
      (∀ v x, 0 ≤ A v x) ∧ (∀ v, ∑ x, A v x = 1) ∧
      (∀ v x, p (f v x) = w v * A v x) ∧
      (∀ v x, 0 < w v → 0 < A v x → 0 < p (f v x)) ∧
      ent p ≤ log (Fintype.card α) + (∑ v, w v * ent (A v)) := by
  classical
  let w (v : α) := ∑ x : β, p (f v x)
  let A (v : α) (x : β) :=
    if w v = 0 then (if x = 0 then (1 : ℝ) else 0) else p (f v x) / w v
  have hw (v : α) : 0 ≤ w v := sum_nonneg fun _ _ => hp _
  have hws : ∑ v, w v = 1 := (splitSum p).symm.trans hs
  have ha (v : α) (x : β) : 0 ≤ A v x := by
    unfold A
    split
    · split <;> norm_num
    exact div_nonneg (hp _) (hw v)
  have he (v : α) (x : β) : p (f v x) = w v * A v x := by
    by_cases hz : w v = 0
    · have hle : p (f v x) ≤ w v := single_le_sum
        (f := fun y => p (f v y)) (fun _ _ => hp _) (mem_univ x)
      rw [hz, zero_mul]
      exact le_antisymm (hle.trans_eq hz) (hp _)
    · unfold A
      rw [ite_eq_right hz, mul_div_cancel₀ _ hz]
  have has (v : α) : ∑ x, A v x = 1 := by
    by_cases hz : w v = 0
    · simp [A, hz]
    · apply mul_left_cancel₀ hz
      rw [mul_sum, mul_one]
      exact sum_congr rfl fun x _ => (he v x).symm
  refine ⟨w, A, hw, hws, ha, has, he, ?_, ?_⟩
  · intro v x hv hx
    rw [he]
    exact mul_pos hv hx
  · have h := ent_le_log_card w hw hws
    rw [ent_parts f splitSum has he]
    exact add_le_add_left h _

end

theorem split_law {n : ℕ} (hn : 1 ≤ n) {p : Block.Coord (n + 13) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    ∃ (w : Fin 1594323 → ℝ) (A : Fin 1594323 → Block.Coord n → ℝ),
      (∀ v, 0 ≤ w v) ∧ (∑ v, w v = 1) ∧
      (∀ v x, 0 ≤ A v x) ∧ (∀ v, ∑ x, A v x = 1) ∧
      (∀ v x, p (pack v x) = w v * A v x) ∧
      (∀ v x, 0 < w v → 0 < A v x → 0 < p (pack v x)) ∧
      ent p ≤ log 1594323 + (∑ v, w v * ent (A v)) := by
  have h := disintegrate (pack (n := n)) (sum_pack hn) hp hs
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  exact h

end Sweep
end CollatzLocal.Narrow
end
