module

public import Level.Count.Selection.ProfileCyclic

/-!
# Cyclic growth with allocation-dependent offsets

Lift the output to an interval one ternary period longer than the input.
It now contains a representative of every translated binary destination.
The cardinality is still normalized by the length of the input interval.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

open Finset
open Route (P)
open scoped Pointwise

variable {m n k i lo hi : ℕ} {u : ZMod (P n)} {T : Finset (ZMod (P n))}

/-- Each allocation has its own translation into the enlarged interval.
The translations are specified before the input and output sets. -/
def Allocated (m k : ℕ) (R : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (N : ℕ) (d : ℕ → ℕ), (∀ j, d j < N) →
    ∀ U ⊆ range (2 ^ m), ∀ V ⊆ range (2 ^ m + N),
    (∀ (j : ℕ), ∀ x ∈ U, ∀ y < 2 ^ m, R j x y → y + d j ∈ V) →
    shift ((k : ℝ) / 512) (U.card / ((2 ^ m : ℕ) : ℝ)) ≤ V.card / ((2 ^ m : ℕ) : ℝ)

/-- The translation set covers enough destinations even if different
allocations require different common translates. -/
def Wide (m : ℕ) (T : Finset (ZMod (P n))) (u : ZMod (P n)) (k : ℕ) : Prop :=
  ∀ U ⊆ range (2 ^ m), ∀ V ⊆ range (2 ^ m + P n),
    (∀ x ∈ U, ∀ y < 2 ^ m + P n, u * ((y : ZMod (P n)) - x) ∈ T → y ∈ V) →
    shift ((k : ℝ) / 512) (U.card / ((2 ^ m : ℕ) : ℝ)) ≤ V.card / ((2 ^ m : ℕ) : ℝ)

private theorem Wide.nonempty (h : Wide m T u k) : T.Nonempty := by
  by_contra hT
  have he := h _ (Subset.refl _) ∅ (empty_subset _) fun _ _ _ _ h' => (hT ⟨_,h'⟩).elim
  rw [card_range, div_self (by positivity), shift_one, card_empty, Nat.cast_zero, zero_div] at he
  exact (not_le_of_gt zero_lt_one) he

def enlarged (m : ℕ) (u : ZMod (P n)) (Y : Finset (ZMod (P n))) : Finset ℕ :=
  (range (2 ^ m + P n)).filter fun y : ℕ => u * y ∈ Y

private theorem enlarged_upper (hm : 317 * n + 6000 ≤ 200 * m) (hu : IsUnit u)
    (Y : Finset (ZMod (P n))) :
    ((enlarged m u Y).card / ((2 ^ m : ℕ) : ℝ)) ^ 65536 ≤ (Y.card / (P n : ℝ)) ^ 65536 * 2 := by
  let j := 2 ^ m / P n
  have hj : j * P n ≤ 2 ^ m := Nat.div_mul_le_self _ _
  have htop : 2 ^ m + P n ≤ (j + 2) * P n := by
    have hr := Nat.mod_lt (2 ^ m) (NeZero.pos (P n))
    have hd : j * P n + 2 ^ m % P n = 2 ^ m := Nat.div_add_mod' _ _
    rw [Nat.add_mul]
    omega
  have hcnt : (enlarged m u Y).card ≤ (j + 2) * Y.card := by
    have hmap : (enlarged m u Y).card ≤ (range (j + 2) ×ˢ Y).card := by
      refine card_le_card_of_injOn (fun y : ℕ => (y / P n, u * y)) ?_ ?_
      · intro y hy
        obtain ⟨hy,hy'⟩ := mem_filter.mp hy
        exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos (P n))).mpr
          ((mem_range.mp hy).trans_le htop)), hy'⟩
      intro y _ z _ he
      obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
      have hr : y % P n = z % P n := (ZMod.natCast_eq_natCast_iff y z (P n)).mp
        (hu.mul_left_cancel he₂)
      exact (Nat.mod_add_div y (P n)).symm.trans
        (by rw [he₁, hr]; exact Nat.mod_add_div _ _)
    rwa [card_product, card_range] at hmap
  have hper : 262144 * P n ≤ 2 ^ m := by
    have h : P n ≤ 2 ^ (m - 18) := by
      unfold P
      apply le_of_pow_le_pow_left₀ (n := 200) (by decide) (by positivity)
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (n - 1), pow_mul]
      calc
        _ ≤ (2 ^ 317) ^ (n - 1) := Nat.pow_le_pow_left (by decide +kernel) _
        _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ 2 ^ 18 * 2 ^ (m - 18) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [← pow_add, show 18 + (m - 18) = m by omega]
  have hsize : 131071 * ((j + 2) * P n) ≤ 131072 * 2 ^ m := by
    rw [Nat.add_mul]
    omega
  have hfinal : 131071 * (enlarged m u Y).card * P n ≤ Y.card * (131072 * 2 ^ m) := by
    calc
      _ = (enlarged m u Y).card * (131071 * P n) := by ac_rfl
      _ ≤ (j + 2) * Y.card * (131071 * P n) := Nat.mul_le_mul_right _ hcnt
      _ = Y.card * (131071 * ((j + 2) * P n)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hsize
  have hp : (0 : ℝ) < P n := by unfold P; positivity
  let x := (enlarged m u Y).card / ((2 ^ m : ℕ) : ℝ)
  have hraw : 131071 / 131072 * x ≤ Y.card / (P n : ℝ) := by
    unfold x
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hfinal
  have h₁ : (1 / 2 : ℝ) ≤ (131071 / 131072 : ℝ) ^ 65536 := by
    rw [show (131071 / 131072 : ℝ) = 1 + -(1 / 131072 : ℝ) by norm_num]
    exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1 + (↑(65536 : ℕ) : ℝ) * -(1 / 131072))
      (one_add_mul_le_pow (by norm_num) 65536)
  have hx : 0 ≤ x := by unfold x; positivity
  rw [← div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = (1 / 2 : ℝ) * x ^ 65536 := by rw [one_div, inv_mul_eq_div]
    _ ≤ (131071 / 131072 : ℝ) ^ 65536 * x ^ 65536 :=
      mul_le_mul_of_nonneg_right h₁ (pow_nonneg hx _)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hraw _

/-- The same two alternatives as for a fixed translate, with the
same two one-unit allowances. -/
theorem cyclic_growth_wide (hm : 317 * n + 6000 ≤ 200 * m)
    (hu : IsUnit u) (hw : Wide m T u k)
    (hl : cdf (6 - (i : ℝ) / 512) ^ 65536 * 2 ^ lo ≤ 1)
    (hh : 1 ≤ cdf (6 - ((i - k : ℕ) : ℝ) / 512) ^ 65536 * 2 ^ hi)
    (X : Finset (ZMod (P n))) :
    X.card ^ 65536 * 2 ^ (lo - hi - 2) ≤ (X + T).card ^ 65536 ∨
      P n ^ 65536 * 2 ^ (lo - hi - 2) ≤ (X + T).card ^ 65536 * 2 ^ lo := by
  let U := lifted m (fun z => u * z) X
  let V := enlarged m u (X + T)
  have h₁ : Function.Bijective (fun z => u * z) :=
    IsUnit.isUnit_iff_mulLeft_bijective.mp hu
  have he : shift ((k : ℝ) / 512) (U.card / ((2 ^ m : ℕ) : ℝ)) ≤
      V.card / ((2 ^ m : ℕ) : ℝ) := by
    refine hw U (filter_subset _ _) V (filter_subset _ _) ?_
    intro x hx y hy ht
    have hux : u * (x : ZMod (P n)) ∈ X := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_range.mpr hy, mem_add.mpr ⟨_,hux,_,ht,by ring⟩⟩
  have hsize : U.card ≤ 2 ^ m := (card_filter_le _ _).trans_eq (card_range _)
  exact mesh_growth (a := U.card / ((2 ^ m : ℕ) : ℝ)) (b := V.card / ((2 ^ m : ℕ) : ℝ))
    (p := cdf (6 - (i : ℝ) / 512)) (q := cdf (6 - ((i - k : ℕ) : ℝ) / 512))
    (w := 65536) (lo := lo) (hi := hi) (shift_shape (by positivity : 0 ≤ (k : ℝ) / 512))
    (NeZero.pos (P n)) (card_le_card_add_right hw.nonempty)
    ⟨by positivity, (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hsize)⟩
    (by positivity) ⟨cdf_pos _, (cdf_lt_one _).le⟩ (cdf_pos _).le
    he (mesh_cdf_le i k) hl hh (lift_bounds hm h₁ X).1 (enlarged_upper hm hu (X + T))

end CollatzLocal.Narrow.Gauss
end
