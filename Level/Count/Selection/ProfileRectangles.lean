module

public import Level.Count.Selection.ProfileWide
public import Level.Count.Selection.ProfileProduct
public import Level.Count.Selection.ProfileDisk

/-!
# Combining allocations with distinct offsets

Each direction in the disk can use a different allocation. Adding its
fixed offset permutes the low addresses and keeps the high addresses
distinct inside each fiber of a single enlarged output interval.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

open Finset Disk

/-- Independent windows may use the smaller of their two shifts.
The high relation is chosen separately at each low pair. -/
theorem gaussian_product {α β : Type*} {S : Finset α} {T : Finset β}
    {L : α → α → Prop} {H : α → α → β → β → Prop} {a b : ℝ}
    (hs : S.Nonempty) (ht : T.Nonempty) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : Expands (shift a) S L)
    (hh : ∀ x ∈ S, ∀ y ∈ S, L x y → Expands (shift b) T (H x y)) :
    Expands (shift (min a b)) (S ×ˢ T) (fun p q => L p.1 q.1 ∧ H p.1 q.1 p.2 q.2) :=
  (shift_shape (le_min ha hb)).product hs ht
    (hl.weaken hs (fun t _ => shift_le (min_le_left _ _) t))
    (fun x hx y hy hxy => (hh x hx y hy hxy).weaken ht (fun t _ => shift_le (min_le_right _ _) t))

/-- A split inside an overlapping sequence of windows. The low relation
and the attached high relations may depend on the requested direction. -/
theorem Disk.product {α β : Type*} {S : Finset α} {T : Finset β}
    {R : α × β → α × β → Prop} {c : ℝ}
    (hs : S.Nonempty) (ht : T.Nonempty) (hc : 0 ≤ c)
    (hR : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 ≤ c ^ 2 →
      ∃ (L : α → α → Prop) (H : α → α → β → β → Prop),
        Expands (shift a) S L ∧
        (∀ x ∈ S, ∀ y ∈ S, L x y → Expands (shift b) T (H x y)) ∧
        ∀ x ∈ S, ∀ y ∈ S, L x y → ∀ i ∈ T, ∀ j ∈ T, H x y i j → R (x,i) (y,j)) :
    Expands (shift c) (S ×ˢ T) R := by
  classical
  rcases hc.eq_or_lt with he|hc
  · subst c
    obtain ⟨L,H,hL,hH,h⟩ := hR 0 0 le_rfl le_rfl (by norm_num)
    apply ((shift_shape le_rfl).product hs ht hL hH).mono
    intro x hx y hy hxy
    obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
    obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
    exact h _ hx₁ _ hy₁ hxy.1 _ hx₂ _ hy₂ hxy.2
  intro U hu V hv hUV
  let A (W : Finset (α × β)) (x : α) := T.filter fun i => (x,i) ∈ W
  let p (W : Finset (α × β)) (x : α) := (A W x).card / (T.card : ℝ)
  have hn : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr ht
  have hp (W : Finset (α × β)) (x : α) : p W x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by unfold p; positivity, (div_le_one hn).mpr (Nat.cast_le.mpr (card_filter_le _ _))⟩
  have hd : Dominates S (p U) (p V) c := by
    intro t a b ha hb hab
    obtain ⟨L,H,hL,hH,h⟩ := hR b a hb ha (by rwa [add_comm])
    rw [tail_eq,tail_eq]
    apply hL _ (filter_subset _ _) _ (filter_subset _ _)
    intro x hx y hy hxy
    obtain ⟨hx',hsx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hy,?_⟩
    rw [← shift_cdf]
    apply (shift_mono a (Set.Ioo_subset_Icc_self (cdf_mem t)) (hp U x) hsx).trans
    refine hH x hx' y hy hxy (A U x) (filter_subset _ _) (A V y) (filter_subset _ _) ?_
    intro i hi j hj hij
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hj, hUV (x,i) hi'' (y,j) (mem_product.mpr ⟨hy,hj⟩)
      (h x hx' y hy hxy i hi' j hj hij)⟩
  rw [fiber_mean hu, fiber_mean hv]
  exact hd.compare hs (fun i _ => hp U i) (fun i _ => hp V i) hc

/-- One sufficient allocation can be retained for all inputs. -/
theorem Allocated.of_one {m k j : ℕ} {R : ℕ → ℕ → ℕ → Prop}
    (h : Expands (shift ((k : ℝ)/512)) (range (2 ^ m)) (R j)) : Allocated m k R := by
  intro N d _ U hu V _ he
  let W := (range (2 ^ m)).filter fun y => y + d j ∈ V
  have hh := h U hu W (filter_subset _ _) fun x hx y hy hxy =>
    mem_filter.mpr ⟨hy,he j x hx y (mem_range.mp hy) hxy⟩
  have hcnt : W.card ≤ V.card := by
    refine card_le_card_of_injOn (fun y => y + d j) (fun y hy => (mem_filter.mp hy).2) ?_
    exact fun _ _ _ _ heq => Nat.add_right_cancel heq
  rw [card_range] at hh
  exact hh.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcnt) (by positivity))

/-- A family of available low/high shift rectangles covers the disk. -/
def Rectangles (l h k : ℕ) (R : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 ≤ ((k : ℝ) / 512) ^ 2 →
    ∃ (j : ℕ) (L : ℕ → ℕ → Prop) (H : ℕ → ℕ → ℕ → ℕ → Prop),
      Expands (shift a) (range (2 ^ l)) L ∧
      (∀ x < 2 ^ l, ∀ y < 2 ^ l, L x y → Expands (shift b) (range (2 ^ h)) (H x y)) ∧
      ∀ x < 2 ^ l, ∀ y < 2 ^ l, L x y → ∀ u < 2 ^ h, ∀ v < 2 ^ h, H x y u v →
        R j (pack l (x,u)) (pack l (y,v))

namespace Rectangles

noncomputable section
variable {l h k : ℕ} {R : ℕ → ℕ → ℕ → Prop} {U V : Finset ℕ}

private def sectionAt (U : Finset ℕ) (l h i : ℕ) :=
  (range (2 ^ h)).filter fun j => pack l (i,j) ∈ U

private def input (U : Finset ℕ) (l h i : ℕ) : ℝ :=
  (sectionAt U l h i).card / ((2 ^ h : ℕ) : ℝ)

private def output (V : Finset ℕ) (l h i : ℕ) : ℝ :=
  min 1 (((V.filter fun y => y % 2 ^ l = i).card : ℝ) / ((2 ^ h : ℕ) : ℝ))

private theorem input_mean (hu : U ⊆ range (2 ^ (l+h))) :
    avg (range (2 ^ l)) (input U l h) = U.card / ((2 ^ (l+h) : ℕ) : ℝ) := by
  let S := range (2 ^ l) ×ˢ range (2 ^ h)
  have he : (S.filter fun p => pack l p ∈ U).card = U.card := by
    refine card_bij (fun p _ => pack l p) (fun _ hp => (mem_filter.mp hp).2)
      (fun _ hp _ hq e => (pack_bij l h).injOn (mem_filter.mp hp).1 (mem_filter.mp hq).1 e) ?_
    intro u hu'
    obtain ⟨p,hp,rfl⟩ := (pack_bij l h).surjOn (hu hu')
    exact ⟨p, mem_filter.mpr ⟨hp,hu'⟩,rfl⟩
  have hsum : (∑ i ∈ range (2 ^ l), (sectionAt U l h i).card) = U.card := by
    rw [← he]
    simp only [sectionAt, S, card_filter, sum_product]
  unfold avg input
  rw [← sum_div, ← Nat.cast_sum, hsum, card_range, div_div, pow_add, Nat.cast_mul,
    mul_comm ((2 ^ h : ℕ) : ℝ)]

private theorem output_mean (V : Finset ℕ) (l h : ℕ) :
    avg (range (2 ^ l)) (output V l h) ≤ V.card / ((2 ^ (l+h) : ℕ) : ℝ) := by
  have hsum : (∑ i ∈ range (2 ^ l), (V.filter fun y => y % 2 ^ l = i).card) ≤ V.card := by
    rw [sum_card_fiberwise_eq_card_filter V (range (2 ^ l)) (fun y => y % 2 ^ l)]
    exact card_filter_le _ _
  unfold avg output
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun _ _ => min_le_right _ _)
    (by positivity)) ?_
  rw [← sum_div, ← Nat.cast_sum, card_range, div_div, pow_add, Nat.cast_mul,
    mul_comm ((2 ^ h : ℕ) : ℝ)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hsum) (by positivity)

private theorem high {x y d : ℕ} {H : ℕ → ℕ → Prop} {b : ℝ}
    (hh : Expands (shift b) (range (2 ^ h)) H)
    (he : ∀ u ∈ sectionAt U l h x, ∀ v < 2 ^ h, H u v → pack l (y,v) + d ∈ V) :
    shift b (input U l h x) ≤ output V l h ((y+d) % 2 ^ l) := by
  let W := (range (2 ^ h)).filter fun v => pack l (y,v) + d ∈ V
  have h₁ := hh (sectionAt U l h x) (filter_subset _ _) W (filter_subset _ _)
    (fun u hu v hv huv => mem_filter.mpr ⟨hv,he u hu v (mem_range.mp hv) huv⟩)
  rw [card_range] at h₁
  have h₂ : W.card ≤ (V.filter fun z => z % 2 ^ l = (y+d) % 2 ^ l).card := by
    refine card_le_card_of_injOn (fun v => pack l (y,v) + d) ?_ ?_
    · intro v hv
      refine mem_filter.mpr ⟨(mem_filter.mp hv).2,?_⟩
      change (y + 2 ^ l * v + d) % 2 ^ l = (y+d) % 2 ^ l
      rw [add_right_comm, Nat.add_mul_mod_self_left]
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ l)
      (Nat.add_left_cancel (Nat.add_right_cancel hab))
  have h₃ : W.card ≤ 2 ^ h := (card_filter_le _ _).trans_eq (card_range _)
  exact h₁.trans (le_min ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr h₃))
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₂) (by positivity)))

private theorem tails (hR : Rectangles l h k R) (d : ℕ → ℕ)
    (he : ∀ j : ℕ, ∀ x ∈ U, ∀ y < 2 ^ (l+h), R j x y → y + d j ∈ V) :
    Dominates (range (2 ^ l)) (input U l h) (output V l h) ((k : ℝ)/512) := by
  intro t a b ha hb hab
  obtain ⟨j,L,H,hL,hH,hm⟩ := hR b a hb ha (by rwa [add_comm])
  let A := (range (2 ^ l)).filter fun x => cdf t ≤ input U l h x
  let B := (range (2 ^ l)).filter fun y => cdf (t+a) ≤ output V l h ((y+d j) % 2 ^ l)
  have hlow : shift b (A.card / ((2 ^ l : ℕ) : ℝ)) ≤ B.card / ((2 ^ l : ℕ) : ℝ) := by
    rw [← card_range (2 ^ l)]
    refine hL A (filter_subset _ _) B (filter_subset _ _) ?_
    intro x hx y hy hxy
    obtain ⟨hx', hcx⟩ := mem_filter.mp hx
    have h₁ := mem_range.mp hx'
    have h₂ := mem_range.mp hy
    refine mem_filter.mpr ⟨hy,?_⟩
    have ht : input U l h x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by unfold input; positivity, (div_le_one (by positivity)).mpr
        (Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _)))⟩
    rw [← shift_cdf]
    apply (shift_mono a (Set.Ioo_subset_Icc_self (cdf_mem t)) ht hcx).trans
    apply high (hH x h₁ y h₂ hxy)
    intro u hu v hv huv
    obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu
    have hpack : pack l (y,v) < 2 ^ (l+h) := mem_range.mp
      ((pack_bij l h).mapsTo (mem_product.mpr ⟨hy,mem_range.mpr hv⟩))
    exact he j _ hu₂ _ hpack (hm x h₁ y h₂ hxy u (mem_range.mp hu₁) v hv huv)
  rw [tail_eq, tail_eq, card_range]
  apply hlow.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun y => (y+d j)%2^l) ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),(mem_filter.mp hy).2⟩
  intro x hx y hy hxy
  exact (Nat.ModEq.add_right_cancel' (d j) hxy).eq_of_lt_of_lt
    (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)

private theorem allocated_pos (hR : Rectangles l h k R) (hk : 0 < k) : Allocated (l+h) k R := by
  intro N d _ U hu V _ he
  have hs : (range (2 ^ l)).Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  rw [← input_mean hu]
  refine ((tails hR d he).compare hs ?_ ?_ (by positivity)).trans (output_mean V l h)
  · intro i _
    exact ⟨by unfold input; positivity, (div_le_one (by positivity)).mpr
      (Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _)))⟩
  intro i _
  exact ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩

theorem allocated (hR : Rectangles l h k R) : Allocated (l+h) k R := by
  by_cases hk : 0 < k
  · exact allocated_pos hR hk
  have hs : (range (2 ^ l)).Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  have ht : (range (2 ^ h)).Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  have hz : (k : ℝ)/512 = 0 := by simp [show k = 0 by omega]
  obtain ⟨j,L,H,hL,hH,hm⟩ := hR 0 0 le_rfl le_rfl (by rw [hz]; norm_num)
  apply Allocated.of_one (j := j)
  rw [hz]
  have hp := (shift_shape le_rfl).product (H := H) hs ht hL
    (fun x hx y hy => hH x (mem_range.mp hx) y (mem_range.mp hy))
  apply hp.transport _ _ (pack_bij l h) (pack_bij l h)
  intro x hx y hy hxy
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  exact hm x.1 (mem_range.mp hx₁) y.1 (mem_range.mp hy₁) hxy.1
    x.2 (mem_range.mp hx₂) y.2 (mem_range.mp hy₂) hxy.2

end
end Rectangles
end CollatzLocal.Narrow.Gauss
end
