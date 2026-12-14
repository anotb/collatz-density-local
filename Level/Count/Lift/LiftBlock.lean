module

public import Level.Count.Lift.LiftMirror
public import Level.Count.Word.Append

/-!
# Testing fixed inverse blocks in a single low slice

The block relation only refers to binary words and ternary residues. Every
row for the mixed estimate can use all legal words at its own duration.
The same low slice of the new failure set works for every earlier budget.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset CollatzPosDens.Level.FixedTime

def Link (n r L x y : ℕ) : Prop :=
  ∃ w : BWord, w.length = L ∧ ones w = r ∧
    Fold.numerator w + 3 ^ r * y ≡ 2 ^ L * x [MOD 3 ^ (n + r)]

variable {G : Finset ℕ} {q R C n r L x y i a v : ℕ}

theorem Link.attach (h : Link (q + R) r L x y) (hy : Routed G q R C y) :
    Routed G q (R + r) (C + L) x := by
  obtain ⟨w, hw, hr, hc⟩ := h
  obtain ⟨u, hu, hR, z, hz, hb, hm⟩ := hy
  refine ⟨w ++ u, by simp [hw, hu, add_comm], by simp [hr, hR, add_comm], z, hz, hb, ?_⟩
  rw [Fold.Joined.append_value, hu, hr, ← add_assoc q R r]
  have hmod : 3 ^ (q + R + r) = 3 ^ r * 3 ^ (q + R) := by rw [add_comm (q + R), pow_add]
  have h₁ := hc.mul_left (2 ^ C)
  rw [hmod] at h₁ ⊢
  calc
    _ = 2 ^ C * Fold.numerator w + 3 ^ r * (Fold.numerator u + 3 ^ R * z) := by
      rw [pow_add]; ring
    _ ≡ 2 ^ C * Fold.numerator w + 3 ^ r * (2 ^ C * y) [MOD 3 ^ r * 3 ^ (q + R)] :=
      (hm.mul_left' _).add_left _
    _ = 2 ^ C * (Fold.numerator w + 3 ^ r * y) := by ring
    _ ≡ 2 ^ C * (2 ^ L * x) [MOD 3 ^ r * 3 ^ (q + R)] := h₁
    _ = _ := by rw [pow_add, mul_assoc]

def address (r i a X : ℕ) := i + 3 * (a + 3 ^ r * X)

noncomputable def failures (G : Finset ℕ) (q R C i : ℕ) : Finset ℕ := by
  classical
  exact (range (3 ^ (q + R - 1))).filter fun X => ¬ Routed G q R C (i + 3 * X)

noncomputable def slice (G : Finset ℕ) (q R C r i a : ℕ) : Finset ℕ := by
  classical
  exact (range (3 ^ (q + R - 1))).filter fun X =>
    ¬ Routed G q (R + r) C (address r i a X)

theorem slice_subset (G : Finset ℕ) (q R C r i a : ℕ) :
    slice G q R C r i a ⊆ range (3 ^ (q + R - 1)) := by
  classical
  exact filter_subset _ _

theorem worst_slice (G : Finset ℕ) (hq : 0 < q) (R C r i : ℕ) :
    ∃ a < 3 ^ r, bad G q (R + r) C i ≤ 3 ^ r * (slice G q R C r i a).card := by
  classical
  let m := 3 ^ r
  let N := 3 ^ (q + R - 1)
  let A := (range m ×ˢ range N).filter fun p =>
    ¬ Routed G q (R + r) C (address r i p.1 p.2)
  have hsize : 3 ^ (q + (R + r) - 1) = N * m := by
    rw [show q + (R + r) - 1 = q + R - 1 + r by omega, pow_add]
  have hm : 0 < m := by unfold m; positivity
  have ht : bad G q (R + r) C i ≤ A.card := by
    apply card_le_card_of_injOn fun X => (X % m, X / m)
    · intro X hX
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hX
      rw [mem_range, hsize] at h₁
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr h₁)⟩, ?_⟩
      change ¬ Routed G q (R + r) C (i + 3 * (X % m + m * (X / m)))
      rwa [Nat.mod_add_div]
    · intro X _ Y _ e
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
      exact (Nat.mod_add_div X m).symm.trans (by rw [h₁, h₂]; exact Nat.mod_add_div Y _)
  let f (a : ℕ) := (slice G q R C r i a).card
  have hsum : A.card = ∑ a ∈ range m, f a := by
    simp only [A, f, slice, N, card_eq_sum_ones, sum_filter, sum_product]
  obtain ⟨a, ha, hmax⟩ := exists_max_image (range m) f
    ⟨0, mem_range.mpr hm⟩
  refine ⟨a, mem_range.mp ha, (ht.trans_eq hsum).trans ?_⟩
  have h := sum_le_sum hmax
  rw [sum_const, smul_eq_mul, card_range] at h
  exact h

/-- Endpoints in output digit y of all legal blocks from U. -/
noncomputable def outSet (n r L i a y : ℕ) (U : Finset ℕ) : Finset ℕ := by
  classical
  exact (range (3 ^ (n - 1))).filter fun T =>
    ∃ X ∈ U, Link n r L (address r i a X) (y + 3 * T)

noncomputable def outCount (n r L i a : ℕ) (U : Finset ℕ) : ℕ :=
  max (outSet n r L i a 1 U).card (outSet n r L i a 2 U).card

theorem old_failure (G : Finset ℕ) (q R C r L i a y : ℕ) :
    (outSet (q + R) r L i a y (slice G q R (C + L) r i a)).card ≤
      bad G q R C y := by
  classical
  apply card_le_card
  intro T hT
  obtain ⟨ht, X, hX, h⟩ := mem_filter.mp hT
  exact mem_filter.mpr ⟨ht, fun hy => (mem_filter.mp hX).2 (h.attach hy)⟩

theorem out_small (h : Deficit G q R C v) (r L i a : ℕ) :
    outCount (q + R) r L i a (slice G q R (C + L) r i a) ^ 65536 * 2 ^ v ≤
      (3 ^ (q + R - 1)) ^ 65536 := by
  have he := max_le_max (old_failure G q R C r L i a 1) (old_failure G q R C r L i a 2)
  have hb : max (bad G q R C 1) (bad G q R C 2) ^ 65536 * 2 ^ v ≤
      (3 ^ (q + R - 1)) ^ 65536 := by
    rcases le_total (bad G q R C 1) (bad G q R C 2) with hle | hle
    · rw [max_eq_right hle]
      exact h 2 (.inr rfl)
    rw [max_eq_left hle]
    exact h 1 (.inl rfl)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he _)).trans hb

/-- Inputs having at least one legal block to the chosen output classes. -/
noncomputable def inSet (n r L i a y : ℕ) (Y : Finset ℕ) : Finset ℕ := by
  classical
  exact (range (3 ^ (n - 1))).filter fun X =>
    ∃ T ∈ Y, Link n r L (address r i a X) (y + 3 * T)

theorem old_success (G : Finset ℕ) (q R C r L i a y : ℕ) :
    (inSet (q + R) r L i a y (range (3 ^ (q + R - 1)) \ failures G q R C y)).card ≤
      3 ^ (q + R - 1) - (slice G q R (C + L) r i a).card := by
  classical
  have hb := slice_subset G q R (C + L) r i a
  have hc := card_sdiff_of_subset hb
  rw [card_range] at hc
  rw [← hc]
  apply card_le_card
  intro X hX
  obtain ⟨hx, T, hT, h⟩ := mem_filter.mp hX
  obtain ⟨ht, hn⟩ := mem_sdiff.mp hT
  have hy : Routed G q R C (y + 3 * T) :=
    Classical.byContradiction fun hbad => hn (mem_filter.mpr ⟨ht, hbad⟩)
  exact mem_sdiff.mpr ⟨hx, fun hm => (mem_filter.mp hm).2 (h.attach hy)⟩

end CollatzLocal.Narrow.LiftReplay
end
