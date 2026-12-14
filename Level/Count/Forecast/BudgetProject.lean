module

public import Level.Count.Forecast.BudgetCapacity
public import Level.Count.Forecast.BudgetCompare
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.ModEq

/-!
# Using one power certificate for every shorter active width

A marked move on a large cube restricts to the marks strictly below the
cut. Adjoining all possible upper bits therefore preserves the density
inequality with the same exponent. The final section treats adaptive
offsets in the preliminary 155-bit cube.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset FourRoute.Harper
open Route.Moment (Marks)

/-- On a short cube the same ordered list of coefficients is used. -/
def MarkRelation (m r : ℕ) (b : ℤ) (c : ℕ → ℤ) (x y : Fin (2 ^ m)) : Prop :=
  ∃ j ≤ r, ∃ w : ℤ, Marks c m j w ∧
    w ≡ b * ((y.val : ℤ) - x.val) [ZMOD (2 : ℤ) ^ m]

theorem mark_neighbor {m r : ℕ} {b : ℤ} {c : ℕ → ℤ} (x : Fin (2 ^ m)) :
    ∃ y, MarkRelation m r b c x y := by
  refine ⟨x, 0, Nat.zero_le _, 0, ?_, ?_⟩
  · exact ⟨fun _ => 0, by simp⟩
  · rw [sub_self, mul_zero]

private theorem mark_cut {m n j : ℕ} {c : ℕ → ℤ} {w : ℤ} (h : Marks c n j w) :
    ∃ l ≤ j, ∃ v : ℤ, Marks c m l v ∧ v ≡ w [ZMOD (2 : ℤ) ^ m] := by
  classical
  obtain ⟨f, _, ho, rfl⟩ := h
  by_cases hex : ∃ i, i < j ∧ m ≤ f i
  · let l := Nat.find hex
    have hl : l < j ∧ m ≤ f l := Nat.find_spec hex
    refine ⟨l, hl.1.le, ∑ i ∈ range l, c i * 2 ^ f i,
      ⟨f, ?_, fun i k hik hk => ho i k hik (hk.trans hl.1), rfl⟩, ?_⟩
    · intro i hi
      exact lt_of_not_ge fun hge => Nat.find_min hex hi ⟨hi.trans hl.1, hge⟩
    rw [Int.modEq_iff_dvd, ← sum_range_add_sum_Ico _ hl.1.le, add_sub_cancel_left]
    refine dvd_sum fun i hi => ?_
    obtain ⟨hil, hij⟩ := mem_Ico.mp hi
    have hif : m ≤ f i := hil.eq_or_lt.elim (fun e => by rw [← e]; exact hl.2)
      (fun lt => hl.2.trans (ho l i lt hij).le)
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hif) _
  · exact ⟨j, le_rfl, _, ⟨f, fun i hi => lt_of_not_ge fun h => hex ⟨i, hi, h⟩,
      ho, rfl⟩, Int.ModEq.refl _⟩

theorem mark_reduce {m n r : ℕ} {b : ℤ} {c : ℕ → ℤ} (hmn : m ≤ n)
    {x y : Fin (2 ^ n)} {i j : Fin (2 ^ m)}
    (hx : (x.val : ℤ) ≡ (i.val : ℤ) [ZMOD (2 : ℤ) ^ m])
    (hy : (y.val : ℤ) ≡ (j.val : ℤ) [ZMOD (2 : ℤ) ^ m]) (h : MarkRelation n r b c x y) :
    MarkRelation m r b c i j := by
  obtain ⟨k, hk, w, hw, he⟩ := h
  obtain ⟨l, hl, v, hv, hcut⟩ := mark_cut (m := m) hw
  exact ⟨l, hl.trans hk, v, hv, hcut.trans
    ((Int.ModEq.of_dvd (pow_dvd_pow 2 hmn) he).trans ((hy.sub hx).mul_left b))⟩

private theorem range_image {n : ℕ} (A : Finset (Fin n)) : A.image Fin.val ⊆ range n := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr a.isLt

theorem CubeGain.full {m r s t : ℕ} (hg : CubeGain m r s t) {b : ℤ} {c : ℕ → ℤ}
    (hb : Odd b) (hc : ∀ i, Odd (c i)) :
    PowerGrowth (MarkRelation m r b c) ((s : ℝ) / (s + t)) := by
  intro A B h
  have hm : Covers m r b 0 c (A.image Fin.val) (B.image Fin.val) := by
    intro x hx y hy k hk z hz he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    rw [add_zero] at he
    exact mem_image.mpr ⟨⟨y, hy⟩, h a ha ⟨y, hy⟩ ⟨k, hk, z, hz, he⟩, rfl⟩
  have hf : Function.Injective (Fin.val : Fin (2 ^ m) → ℕ) := fun _ _ e => Fin.ext e
  have he := hg hb hc (range_image A) (range_image B) hm
  rw [card_image_of_injective _ hf, card_image_of_injective _ hf] at he
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact he

theorem CubeGain.short {m n r s t : ℕ} (hg : CubeGain n r s t) (hmn : m ≤ n)
    {b : ℤ} {c : ℕ → ℤ} (hb : Odd b) (hc : ∀ i, Odd (c i)) :
    PowerGrowth (MarkRelation m r b c) ((s : ℝ) / (s + t)) := by
  let K := 2 ^ (n - m)
  have hK : 0 < K := by unfold K; positivity
  have he : K * 2 ^ m = 2 ^ n := by unfold K; rw [← pow_add, Nat.sub_add_cancel hmn]
  let e : Fin K × Fin (2 ^ m) ≃ Fin (2 ^ n) := finProdFinEquiv.trans (finCongr he)
  have lift (u : Fin K × Fin (2 ^ m)) :
      ((e u).val : ℤ) ≡ (u.2.val : ℤ) [ZMOD (2 : ℤ) ^ m] := by
    change ((u.2.val + 2 ^ m * u.1.val : ℕ) : ℤ) ≡ _ [ZMOD _]
    push_cast
    rw [Int.modEq_iff_dvd]
    exact ⟨-(u.1.val : ℤ), by ring⟩
  let up (A : Finset (Fin (2 ^ m))) := (univ ×ˢ A).map e.toEmbedding
  have fraction (A : Finset (Fin (2 ^ m))) :
      ((up A).card : ℝ) / Fintype.card (Fin (2 ^ n)) =
        (A.card : ℝ) / Fintype.card (Fin (2 ^ m)) := by
    rw [Fintype.card_fin, Fintype.card_fin]
    unfold up
    rw [card_map, card_product, card_univ, Fintype.card_fin, ← he,
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
  intro A B h
  rw [← fraction A, ← fraction B]
  apply hg.full hb hc
  intro x hx y hxy
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
  obtain ⟨v, rfl⟩ := e.surjective y
  exact mem_map.mpr ⟨v, mem_product.mpr ⟨mem_univ _, h _ (mem_product.mp hu).2 _
    (mark_reduce hmn (lift u) (lift v) hxy)⟩, rfl⟩

/-- Successive binary splits may use different translations. Only the
unpaid permutation and the paid branch from the larger input are needed. -/
inductive BinaryCover : ℕ → ℕ → ℕ → ℕ → Prop
  | exhausted {m x y : ℕ} (hx : x ≤ 2 ^ m) (hle : x ≤ y) : BinaryCover m 0 x y
  | leaf {r x y : ℕ} (hx : x ≤ 1) (hle : x ≤ y) : BinaryCover 0 r x y
  | split {m r a b u v : ℕ} (ha : a ≤ 2 ^ m) (hb : b ≤ a)
      (big : BinaryCover m (r + 1) a u) (small : BinaryCover m (r + 1) b v)
      (paid : BinaryCover m r a v) : BinaryCover (m + 1) (r + 1) (a + b) (u + v)

theorem BinaryCover.bound {m r x y : ℕ} (h : BinaryCover m r x y) :
    curve m r x ≤ y := by
  induction h with
  | exhausted hx hle => rw [curve_no_marks hx]; exact_mod_cast hle
  | @leaf r x y hx hle =>
    have hb : ball 0 (r + 1) = 1 := by simp [ball, sum_range_succ']
    rcases Nat.eq_zero_or_pos x with rfl | hp
    · simp
    · have he : x = 1 := by omega
      rw [he, Nat.cast_one, curve_one, hb]
      exact_mod_cast (show 1 ≤ y by omega)
  | @split m r a b u v ha hb _ _ _ hi hj hk =>
    rw [Nat.cast_add, Nat.cast_add]
    exact (curve_join m r a b hb ha).trans (add_le_add hi (max_le hj hk))

theorem LongPolygon.growth (h : LongPolygon) {R : Fin (2 ^ 155) → Fin (2 ^ 155) → Prop}
    (hR : ∀ A B : Finset (Fin (2 ^ 155)), (∀ i ∈ A, ∀ j, R i j → j ∈ B) →
      BinaryCover 155 40 A.card B.card) :
    PowerGrowth R (36 / 179) := by
  intro A B hAB
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rcases Nat.eq_zero_or_pos A.card with hx | hx
  · rw [hx, Nat.cast_zero, zero_div, Real.zero_rpow (by norm_num)]
    positivity
  have ha : (A.card : ℝ) ≤ 2 ^ 155 := by
    exact_mod_cast A.card_le_univ.trans_eq (Fintype.card_fin _)
  rw [show (179 : ℝ) = 36 + 143 by norm_num]
  exact (h (by exact_mod_cast show 1 ≤ A.card from hx) ha).trans
    (div_le_div_of_nonneg_right (hR A B hAB).bound (by positivity))

end CollatzLocal.Narrow
end
