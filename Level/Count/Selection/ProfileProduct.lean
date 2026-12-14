module

public import Level.Count.Selection.ProfileLayers
public import Mathlib.Data.Set.Function

/-!
# Product expansion with pair-dependent high relations

A realization of a low move may translate the high coordinate by an
arbitrary amount depending on that move. The fiber argument only uses
expansion of the relation attached to each low pair.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

open Finset

variable {α β : Type*} {F G : ℝ → ℝ} {S : Finset α} {T : Finset β}
  {R : α → α → Prop} {H : α → α → β → β → Prop}

theorem Expands.mono (h : Expands F S R) {R' : α → α → Prop}
    (hr : ∀ x ∈ S, ∀ y ∈ S, R x y → R' x y) : Expands F S R' := by
  intro U hu V hv hUV
  exact h U hu V hv fun x hx y hy hxy => hUV x hx y hy (hr x (hu hx) y hy hxy)

theorem Expands.weaken (h : Expands F S R) (hs : S.Nonempty)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, G x ≤ F x) : Expands G S R := by
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  intro U hu V hv hUV
  exact (hg _ ⟨by positivity, (div_le_one hn).mpr (Nat.cast_le.mpr (card_le_card hu))⟩).trans
    (h U hu V hv hUV)

private theorem pullback_card [DecidableEq β] {U : Finset β} (hu : U ⊆ T)
    (e : α → β) (he : Set.BijOn e S T) :
    (S.filter fun x => e x ∈ U).card = U.card := by
  refine card_bij (fun x _ => e x) (fun _ hx => (mem_filter.mp hx).2)
    (fun _ hx _ hy h => he.injOn (mem_filter.mp hx).1 (mem_filter.mp hy).1 h) ?_
  intro u h
  obtain ⟨x, hx, rfl⟩ := he.surjOn (hu h)
  exact ⟨x, mem_filter.mpr ⟨hx, h⟩, rfl⟩

/-- Each end of the relation may be relabelled independently. -/
theorem Expands.transport (h : Expands F S R) {R' : β → β → Prop}
    (e f : α → β) (he : Set.BijOn e S T) (hf : Set.BijOn f S T)
    (hr : ∀ x ∈ S, ∀ y ∈ S, R x y → R' (e x) (f y)) : Expands F T R' := by
  classical
  have hcard : S.card = T.card := by
    have hh := pullback_card (Subset.refl T) e he
    have he' : (S.filter fun x => e x ∈ T) = S := filter_true_of_mem (fun _ hx => he.mapsTo hx)
    rwa [he'] at hh
  intro U hu V hv hUV
  rw [← hcard, ← pullback_card hu e he, ← pullback_card hv f hf]
  apply h _ (filter_subset _ _) _ (filter_subset _ _)
  intro x hx y hy hxy
  obtain ⟨hx₁, hx₂⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hy, hUV _ hx₂ _ (hf.mapsTo hy) (hr x hx₁ y hy hxy)⟩

/-- Packing the low and high addresses in increasing bit order. -/
def pack (m : ℕ) (p : ℕ × ℕ) := p.1 + 2 ^ m * p.2

theorem pack_bij (m n : ℕ) : Set.BijOn (pack m)
    (↑(range (2 ^ m) ×ˢ range (2 ^ n))) (↑(range (2 ^ (m + n)))) := by
  have hm : 0 < (2 : ℕ) ^ m := by positivity
  have he (p : ℕ × ℕ) (hp : p ∈ range (2 ^ m) ×ˢ range (2 ^ n)) :
      ((pack m p) % 2 ^ m, (pack m p) / 2 ^ m) = p := by
    have hl := mem_range.mp (mem_product.mp hp).1
    rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt hl, zero_add]
  constructor
  · intro p hp
    obtain ⟨_,hy⟩ := mem_product.mp hp
    change pack m p ∈ range (2 ^ (m+n))
    rw [mem_range, pow_add, mul_comm (2 ^ m), ← Nat.div_lt_iff_lt_mul hm,
      show pack m p / 2 ^ m = p.2 from congrArg Prod.snd (he p hp)]
    exact mem_range.mp hy
  constructor
  · intro p hp q hq h
    exact (he p hp).symm.trans (by rw [h]; exact he q hq)
  intro x hx
  have h := mem_range.mp hx
  rw [pow_add, mul_comm] at h
  exact ⟨(x % 2 ^ m, x / 2 ^ m), mem_product.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ hm), mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr h)⟩,
    Nat.mod_add_div x _⟩

theorem fiber_mean [DecidableEq α] [DecidableEq β] {U : Finset (α × β)}
    (hu : U ⊆ S ×ˢ T) :
    U.card / ((S ×ˢ T).card : ℝ) =
      (∑ x ∈ S, ((T.filter fun y => (x,y) ∈ U).card : ℝ) / T.card) / S.card := by
  have he : U.card = ∑ x ∈ S, (T.filter fun y => (x,y) ∈ U).card := by
    rw [card_eq_sum_ite hu, sum_product]
    simp only [sum_boole, Nat.cast_id]
  rw [he, card_product, Nat.cast_mul, ← sum_div, div_div, Nat.cast_sum, mul_comm (T.card : ℝ)]

/-- Finite product theorem for a low move followed by an arbitrary
high move depending on both the low input and the low output. -/
theorem Shape.product (h : Shape F) (hs : S.Nonempty) (ht : T.Nonempty)
    (hR : Expands F S R) (hH : ∀ x ∈ S, ∀ y ∈ S, R x y → Expands F T (H x y)) :
    Expands F (S ×ˢ T) (fun p q => R p.1 q.1 ∧ H p.1 q.1 p.2 q.2) := by
  classical
  intro U hu V hv hUV
  rw [fiber_mean hu, fiber_mean hv]
  refine h.fibers hs (card_pos.mpr ht) hR _ (fun _ _ => card_filter_le _ _) _
    (fun _ _ => by positivity) ?_
  intro x hx y hy hxy
  apply hH x hx y hy hxy _ (filter_subset _ _) _ (filter_subset _ _)
  intro u hu' v hv' huv
  exact mem_filter.mpr ⟨hv', hUV (x,u) (mem_filter.mp hu').2
    (y,v) (mem_product.mpr ⟨hy, hv'⟩) ⟨hxy, huv⟩⟩

end CollatzLocal.Narrow.Gauss
end
