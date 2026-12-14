module

public import Level.Route.MPetridis
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Plünnecke's inequality with different summands

Attach an independent integer coordinate to each summand and make mᵢ
copies in that coordinate. Applying the single-summand inequality to
the union costs a factor r^r. Cartesian powers remove this factor.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay.Mixed

open Finset
open scoped Pointwise

variable {G H : Type} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [DecidableEq H]
variable {r : ℕ} {A T : Finset G} {L : ℝ}

def ExpandsBy (A T : Finset G) (L : ℝ) : Prop :=
  ∀ X ⊆ A, L * (X.card : ℝ) ≤ (X + T).card

private theorem expand_first (h : ExpandsBy A T L) {X Y : Finset (G × H)}
    (hx : ∀ p ∈ X, p.1 ∈ A)
    (hy : ∀ p ∈ X, ∀ t ∈ T, (p.1 + t, p.2) ∈ Y) :
    L * (X.card : ℝ) ≤ Y.card := by
  let V := (X ∪ Y).image Prod.snd
  have h₁ : ∀ p ∈ X, p.2 ∈ V := fun p hp => mem_image_of_mem _ (mem_union_left _ hp)
  have h₂ : ∀ p ∈ Y, p.2 ∈ V := fun p hp => mem_image_of_mem _ (mem_union_right _ hp)
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) h₁,
    card_eq_sum_card_fiberwise (f := Prod.snd) h₂, Nat.cast_sum, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro y _
  let S := X.filter fun p => p.2 = y
  have hS : S.image Prod.fst ⊆ A := by
    rintro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    exact hx _ (mem_filter.mp hp).1
  have hc : (S.image Prod.fst).card = S.card := by
    apply card_image_of_injOn
    intro p hp q hq e
    exact Prod.ext e ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hcard : (S.image Prod.fst + T).card ≤ (Y.filter fun p => p.2 = y).card := by
    apply card_le_card_of_injOn fun a => (a, y)
    · intro a ha
      obtain ⟨x, hxs, t, ht, rfl⟩ := mem_add.mp ha
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hxs
      obtain ⟨hp₁, hp₂⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp₂ ▸ hy p hp₁ t ht, rfl⟩
    · intro a _ b _ e
      exact congrArg Prod.fst e
  have hh := h _ hS
  rw [hc] at hh
  exact hh.trans (Nat.cast_le.mpr hcard)

/-- Cartesian squaring preserves the minimum expansion ratio multiplicatively. -/
theorem ExpandsBy.square (h : ExpandsBy A T L) (hl : 0 ≤ L) :
    ExpandsBy (A ×ˢ A) (T ×ˢ T) (L * L) := by
  intro X hX
  let Y := X + (T ×ˢ (0 : Finset G))
  let Z := X + (T ×ˢ T)
  have h₁ : L * (X.card : ℝ) ≤ Y.card := by
    apply expand_first h (fun p hp => (mem_product.mp (hX hp)).1)
    intro p hp t ht
    exact mem_add.mpr ⟨p, hp, (t, 0), mem_product.mpr ⟨ht, zero_mem_zero⟩,
      by ext <;> simp⟩
  have h₂ : L * ((Y.image Prod.swap).card : ℝ) ≤ (Z.image Prod.swap).card := by
    apply expand_first h
    · intro p hp
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      obtain ⟨x, hx, t, ht, rfl⟩ := mem_add.mp hz
      have he := mem_zero.mp (mem_product.mp ht).2
      simpa [he] using (mem_product.mp (hX hx)).2
    intro p hp b hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    obtain ⟨x, hx, t, ht, rfl⟩ := mem_add.mp hz
    have he := mem_zero.mp (mem_product.mp ht).2
    exact mem_image.mpr ⟨x + (t.1, b), add_mem_add hx
      (mem_product.mpr ⟨(mem_product.mp ht).1, hb⟩), by ext <;> simp [he]⟩
  have hin : Function.Injective (Prod.swap : G × G → G × G) :=
    Function.LeftInverse.injective (g := Prod.swap) (fun p => rfl)
  rw [card_image_of_injective _ hin, card_image_of_injective _ hin] at h₂
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₁ hl).trans h₂

private theorem product_sum (s : Finset (Fin r)) (B : Fin r → Finset G)
    (D : Fin r → Finset H) :
    (∑ i ∈ s, B i ×ˢ D i) = (∑ i ∈ s, B i) ×ˢ (∑ i ∈ s, D i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty, sum_empty]
    ext p
    simp only [mem_zero, mem_product, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi, ih, product_add_product_comm]

private theorem sum_le_many (s : Finset (Fin r)) (B : Fin r → Finset G)
    (h : ∀ i, B i ⊆ T) : (∑ i ∈ s, B i) ⊆ s.card • T := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, succ_nsmul, add_comm _ T]
    exact add_subset_add (h _) ih

private def axis (i : Fin r) (m : ℕ) : Finset (Fin r → ℤ) :=
  (range m).image (fun n : ℕ => Pi.single i (n : ℤ))

private theorem axis_volume (m : Fin r → ℕ) :
    (∏ i, m i) ≤ (∑ i, axis i (m i)).card := by
  let A (i : Fin r) := (range (m i)).image (fun n : ℕ => (n : ℤ))
  have hc : (Fintype.piFinset A).card = ∏ i, m i := by
    rw [Fintype.card_piFinset]
    apply prod_congr rfl
    intro i _
    unfold A
    rw [card_image_of_injective _ (fun _ _ h => Int.ofNat_inj.mp h), card_range]
  rw [← hc]
  apply card_le_card
  intro f hf
  have hsum (s : Finset (Fin r)) :
      (∑ i ∈ s, Pi.single i (f i)) ∈ ∑ i ∈ s, axis i (m i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      apply add_mem_add _ ih
      obtain ⟨n, hn, he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hf i)
      exact mem_image.mpr ⟨n, hn, congrArg (Pi.single i) he⟩
  have he : (∑ i, Pi.single i (f i)) = f := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  exact he ▸ hsum univ

private def unionTagged (B : Fin r → Finset G) (m : Fin r → ℕ) :
    Finset (G × (Fin r → ℤ)) := univ.biUnion fun i => B i ×ˢ axis i (m i)

private theorem upper (A : Finset G) (B : Fin r → Finset G) (m : Fin r → ℕ) :
    ((A ×ˢ (0 : Finset (Fin r → ℤ))) + unionTagged B m).card ≤
      ∑ i, (A + B i).card * m i := by
  let S (i : Fin r) := (A + B i) ×ˢ axis i (m i)
  have hsub : (A ×ˢ (0 : Finset (Fin r → ℤ))) + unionTagged B m ⊆ univ.biUnion S := by
    intro p hp
    obtain ⟨a, ha, t, ht, rfl⟩ := mem_add.mp hp
    obtain ⟨i, hi, hti⟩ := mem_biUnion.mp ht
    have he := add_mem_add ha hti
    rw [product_add_product_comm, zero_add] at he
    exact mem_biUnion.mpr ⟨i, hi, he⟩
  refine (card_le_card hsub).trans ((card_biUnion_le ..).trans ?_)
  apply sum_le_sum
  intro i _
  unfold S axis
  rw [card_product]
  exact Nat.mul_le_mul_left _ (card_image_le.trans_eq (card_range _))

private theorem lower (X : Finset G) (B : Fin r → Finset G) (m : Fin r → ℕ) :
    (X + ∑ i, B i).card * (∏ i, m i) ≤
      ((X ×ˢ (0 : Finset (Fin r → ℤ))) + r • unionTagged B m).card := by
  have hh := sum_le_many univ (fun i => B i ×ˢ axis i (m i))
    (T := unionTagged B m) (fun i p hp => mem_biUnion.mpr ⟨i, mem_univ _, hp⟩)
  rw [card_univ, Fintype.card_fin, product_sum] at hh
  refine (Nat.mul_le_mul_left _ (axis_volume m)).trans ?_
  rw [← card_product]
  apply card_le_card
  have h := add_subset_add (Subset.refl (X ×ˢ (0 : Finset (Fin r → ℤ)))) hh
  rw [product_add_product_comm, zero_add] at h
  exact h

private theorem drop_axis {X : Finset (G × H)} (h : X ⊆ A ×ˢ (0 : Finset H)) :
    ∃ Y ⊆ A, X = Y ×ˢ (0 : Finset H) := by
  refine ⟨X.image Prod.fst, image_subset_iff.mpr (fun p hp => (mem_product.mp (h hp)).1), ?_⟩
  ext p
  rw [mem_product]
  refine ⟨fun hp => ⟨mem_image_of_mem _ hp, (mem_product.mp (h hp)).2⟩, ?_⟩
  rintro ⟨hf, hs⟩
  obtain ⟨q, hq, he⟩ := mem_image.mp hf
  have eq : q = p := Prod.ext he ((mem_zero.mp (mem_product.mp (h hq)).2).trans
    (mem_zero.mp hs).symm)
  exact eq ▸ hq

theorem weighted (ha : A.Nonempty) (B : Fin r → Finset G)
    (h : ExpandsBy A (∑ i, B i) L) (m : Fin r → ℕ) :
    L * ((∏ i, m i : ℕ) : ℝ) ≤
      (((∑ i, (A + B i).card * m i : ℕ) : ℝ) / A.card) ^ r := by
  let D := A ×ˢ (0 : Finset (Fin r → ℤ))
  let U := unionTagged B m
  have hD : D.Nonempty := ha.product ⟨0, zero_mem_zero⟩
  obtain ⟨X, hx, hX, hmin, hit⟩ := Route.Moment.minimize (T := U) hD
  have hxpos : 0 < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  have hlo : L * ((∏ i, m i : ℕ) : ℝ) * X.card ≤ ((X + r • U).card : ℝ) := by
    obtain ⟨Y, hy, he⟩ := drop_axis hx
    rw [he]
    have hc : (Y ×ˢ (0 : Finset (Fin r → ℤ))).card = Y.card := by simp
    rw [hc, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (h Y hy) (by positivity)).trans
      (by exact_mod_cast lower Y B m)
  have hi : (X + U).card / (X.card : ℝ) ≤
      ((∑ i, (A + B i).card * m i : ℕ) : ℝ) / A.card := by
    apply hmin.trans
    have hd : D.card = A.card := by simp [D]
    rw [hd]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (upper A B m)) (by positivity)
  apply le_of_mul_le_mul_right _ hxpos
  exact (hlo.trans (hit r)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hi r) hxpos.le)

end CollatzLocal.Narrow.LiftReplay.Mixed
end

/-!
# Removing the cost of the union

The multiplicities are proportional to the reciprocals of the individual
sumset sizes. The only remaining loss is independent of the ambient group,
so applying the estimate to repeated Cartesian squares removes it.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay.Mixed

open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {r : ℕ} {A : Finset G} {B : Fin r → Finset G} {L : ℝ}

private theorem rough (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty)
    (h : ExpandsBy A (∑ i, B i) L) :
    L * (A.card : ℝ) ^ r ≤ (r : ℝ) ^ r * ∏ i, ((A + B i).card : ℝ) := by
  let f (i : Fin r) := (A + B i).card
  let M := ∏ i, f i
  let m (i : Fin r) := ∏ j ∈ univ.erase i, f j
  have hpos : 0 < (M : ℝ) := by
    exact_mod_cast (prod_pos (fun i _ => (ha.add (hb i)).card_pos) : 0 < M)
  have he (i : Fin r) : f i * m i = M := mul_prod_erase _ _ (mem_univ i)
  have hp : (∏ i, m i) * M = M ^ r := by
    rw [mul_comm]
    change (∏ i, f i) * (∏ i, m i) = M ^ r
    rw [← prod_mul_distrib]
    simp only [he, prod_const, card_univ, Fintype.card_fin]
  have hs : ∑ i, (A + B i).card * m i = r * M := by
    change ∑ i, f i * m i = _
    simp only [he, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hh := weighted ha B h m
  rw [hs, Nat.cast_mul, div_pow] at hh
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast ha.card_pos
  have hh' := (le_div_iff₀ (pow_pos hc r)).mp hh
  have hp' : ((∏ i, m i : ℕ) : ℝ) * (M : ℝ) = (M : ℝ) ^ r := by exact_mod_cast hp
  have hM : ∏ i, ((A + B i).card : ℝ) = M := by simp [M, f]
  rw [hM]
  apply le_of_mul_le_mul_right _ (pow_pos hpos r)
  calc
    _ = L * ((∏ i, m i : ℕ) : ℝ) * (A.card : ℝ) ^ r * M := by rw [← hp']; ring
    _ ≤ ((r : ℝ) * M) ^ r * M := mul_le_mul_of_nonneg_right hh' hpos.le
    _ = _ := by rw [mul_pow]; ring

private theorem amplify (n : ℕ) (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty)
    (hl : 0 ≤ L) (h : ExpandsBy A (∑ i, B i) L) :
    (L * (A.card : ℝ) ^ r) ^ (2 ^ n) ≤
      (r : ℝ) ^ r * (∏ i, ((A + B i).card : ℝ)) ^ (2 ^ n) := by
  induction n generalizing G L with
  | zero => simpa only [pow_zero, pow_one] using rough ha hb h
  | succ n ih =>
    have hsq : ExpandsBy (A ×ˢ A) (∑ i, B i ×ˢ B i) (L * L) := by
      rw [product_sum]
      exact h.square hl
    have hh := ih (ha.product ha) (fun i => (hb i).product (hb i)) (mul_nonneg hl hl) hsq
    simp only [product_add_product_comm, card_product, Nat.cast_mul, prod_mul_distrib] at hh
    have h1 : L * L * ((A.card : ℝ) * A.card) ^ r = (L * (A.card : ℝ) ^ r) ^ 2 := by
      rw [mul_pow]; ring
    rw [h1, ← pow_two (∏ i, ((A + B i).card : ℝ)), ← pow_mul, ← pow_mul] at hh
    rw [pow_succ' (2 : ℕ)]
    exact hh

/-- The minimum expansion under the sum of the different summands is at most
the product of the expansion ratios under the individual summands. -/
theorem bound (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) (hl : 0 ≤ L)
    (h : ExpandsBy A (∑ i, B i) L) :
    L * (A.card : ℝ) ^ r ≤ ∏ i, ((A + B i).card : ℝ) := by
  let M := ∏ i, ((A + B i).card : ℝ)
  have hp : 0 < M := prod_pos fun i _ => by exact_mod_cast (ha.add (hb i)).card_pos
  by_contra! hgt
  have hr : 1 < (L * (A.card : ℝ) ^ r) / M := (one_lt_div hp).mpr hgt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((r : ℝ) ^ r) hr
  have hbig := hn.trans_le (pow_le_pow_right₀ hr.le (show n < 2 ^ n from Nat.lt_two_pow_self).le)
  rw [div_pow, lt_div_iff₀ (pow_pos hp _)] at hbig
  exact hbig.not_ge (amplify n ha hb hl h)

/-- Different-summand Plünnecke, including repetitions. The minimizing subset
is common to the whole sum. -/
theorem minimize (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) :
    ∃ X ⊆ A, X.Nonempty ∧
      (X + ∑ i, B i).card * A.card ^ r ≤ (∏ i, (A + B i).card) * X.card := by
  let score (X : Finset G) := (X + ∑ i, B i).card / (X.card : ℝ)
  have hmem : A ∈ A.powerset.erase ∅ :=
    mem_erase_of_ne_of_mem ha.ne_empty (mem_powerset_self _)
  obtain ⟨X, hX, hmin⟩ := exists_min_image _ score ⟨A, hmem⟩
  rw [mem_erase, mem_powerset, ← nonempty_iff_ne_empty] at hX
  have h : ExpandsBy A (∑ i, B i) (score X) := by
    intro Y hy
    obtain rfl | hy' := Y.eq_empty_or_nonempty
    · simp
    have hm := hmin Y (mem_erase_of_ne_of_mem hy'.ne_empty (mem_powerset.mpr hy))
    exact (le_div_iff₀ (by exact_mod_cast hy'.card_pos : 0 < (Y.card : ℝ))).mp hm
  refine ⟨X, hX.2, hX.1, ?_⟩
  have hx : 0 < (X.card : ℝ) := by exact_mod_cast hX.1.card_pos
  have hm := bound ha hb (show 0 ≤ score X by unfold score; positivity) h
  unfold score at hm
  rw [div_mul_eq_mul_div, div_le_iff₀ hx] at hm
  exact_mod_cast hm

theorem minimize_list (B : List (Finset G)) (ha : A.Nonempty)
    (hb : ∀ S ∈ B, S.Nonempty) :
    ∃ X ⊆ A, X.Nonempty ∧
      (X + B.sum).card * A.card ^ B.length ≤
        (B.map (fun s => (A + s).card)).prod * X.card := by
  have h := minimize (B := B.get) ha (fun i => hb _ (List.get_mem _ _))
  have hs : (∑ i, B.get i) = B.sum := by rw [← List.sum_ofFn, List.ofFn_get]
  have hp : (∏ i, (A + B.get i).card) = (B.map (fun s => (A + s).card)).prod := by
    rw [← List.prod_ofFn]
    have he := List.map_ofFn (f := B.get) (g := fun s => (A + s).card)
    rw [List.ofFn_get] at he
    exact congrArg List.prod he.symm
  rw [hs, hp] at h
  exact h

end CollatzLocal.Narrow.LiftReplay.Mixed
end
