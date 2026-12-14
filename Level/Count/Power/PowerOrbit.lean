module

public import Level.Five.KrawPhaseEnergy
import Level.Dyadic.Order
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Three-term updates on one dyadic orbit

Use the same residue ring from the first bit to the last. Appending a
zero doubles the normalized residue. Appending a one sends R to (2R+1)/3.
The two branches multiply the count polynomial by 1+X and 1-X.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Orbit
open Finset Polynomial CollatzPosDens.Level.FixedTime Five.Kraw Binary
noncomputable section

abbrev Ring16 := ZMod (2 ^ 16)

def coef (r i : ℕ) (x : Ring16) : ℂ :=
  ((2 : ℂ) ^ r)⁻¹ * ∑ w ∈ allWords r,
    (K r (ones w) i : ℂ) * ZMod.stdAddChar (x * residue 16 w)

theorem final (i : ℕ) (x : Ring16) : coef 15 i x = U 15 i x := rfl

theorem initial (i : ℕ) (x : Ring16) : coef 0 i x = if i = 0 then 1 else 0 := by
  by_cases hi : i = 0 <;> simp [coef, allWords, K, row, residue, ones, num, coeff_one, eq_comm, hi]

private theorem phase_zero (x : Ring16) (w : BWord) :
    3 * x * residue 16 (w ++ [false]) = 2 * (3 * x) * residue 16 w := by
  apply ((three_unit 16).pow (ones w)).mul_left_cancel
  rw [mul_left_comm, mul_left_comm ((3 : Ring16) ^ ones w) (2 * _), residue_num,
    show ones w = ones (w ++ [false]) by simp [ones],
    residue_num, num_append]
  simp [num]
  ring

private theorem phase_one (x : Ring16) (w : BWord) :
    3 * x * residue 16 (w ++ [true]) = x + 2*x * residue 16 w := by
  have h : (3 : Ring16) ^ ones w * 3 = 3 ^ ones (w ++ [true]) := by
    rw [ones_append]
    simp [ones, pow_succ]
  apply ((three_unit 16).pow (ones w)).mul_left_cancel
  rw [mul_comm (3 : Ring16) x, mul_assoc x, mul_left_comm _ x, ← mul_assoc _ (3 : Ring16),
    h, residue_num, mul_add,
    mul_left_comm ((3 : Ring16) ^ ones w) (2 * x), residue_num, num_append]
  simp [num]
  ring

private theorem plus {d r : ℕ} (hd : d ≤ r) (i : ℕ) :
    (K (r+1) d i : ℂ) = K r d i + if i = 0 then 0 else (K r d (i-1) : ℂ) := by
  have h : row (r+1) d = row r d + row r d * X := by
    rw [row, row, show r+1-d = r-d+1 by omega, pow_succ]
    ring
  cases i <;> simp [K,h,coeff_mul_X]

private theorem minus (d r i : ℕ) :
    (K (r+1) (d+1) i : ℂ) = K r d i - if i = 0 then 0 else (K r d (i-1) : ℂ) := by
  have h : row (r+1) (d+1) = row r d - row r d * X := by
    rw [row, row, Nat.add_sub_add_right, pow_succ (1 - X)]
    ring
  cases i <;> simp [K,h,coeff_mul_X]

def prev (r i : ℕ) (x : Ring16) : ℂ := if i = 0 then 0 else coef r (i-1) x

theorem step (r i : ℕ) (x : Ring16) :
    coef (r+1) i (3*x) =
      (coef r i (2*(3*x)) + prev r i (2*(3*x)) +
        ZMod.stdAddChar x * (coef r i (2*x) - prev r i (2*x))) / 2 := by
  have split (F : BWord → ℂ) :
      ∑ v ∈ allWords (r+1), F v =
        ∑ w ∈ allWords r, (F (w ++ [false]) + F (w ++ [true])) := by
    rw [sum_words_append]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_words_cons 0]
    simp [allWords]
  have term (w : BWord) (hw : w ∈ allWords r) :
      (K (r+1) (ones (w ++ [false])) i : ℂ) =
        K r (ones w) i + if i = 0 then 0 else (K r (ones w) (i-1) : ℂ) := by
    rw [ones_append, show ones [false] = 0 by decide, Nat.add_zero]
    exact plus ((ones_le_length w).trans_eq (mem_allWords.mp hw)) _
  have other (w : BWord) :
      (K (r+1) (ones (w ++ [true])) i : ℂ) =
        K r (ones w) i - if i = 0 then 0 else (K r (ones w) (i-1) : ℂ) := by
    rw [ones_append, show ones [true] = 1 by decide]
    exact minus _ _ _
  by_cases hi : i = 0
  · simp only [prev, ite_eq_left hi, add_zero, sub_zero, coef]
    rw [split, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun w hw => ?_
    rw [term w hw,other,phase_zero,phase_one,AddChar.map_add_eq_mul,ite_eq_left hi,
      pow_succ (2 : ℂ),mul_inv_rev]
    ring
  simp only [prev, ite_eq_right hi, coef]
  rw [split, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun w hw => ?_
  rw [term w hw,other,phase_zero,phase_one,AddChar.map_add_eq_mul,ite_eq_right hi,
    pow_succ (2 : ℂ),mul_inv_rev]
  ring

def slot (r j : ℕ) : Ring16 := 2 ^ (15 - r) * 3 ^ (r + j)

def period (r : ℕ) : ℕ := max 2 (2 ^ (r - 1))

theorem slot_period {r : ℕ} (hr : r ≤ 15) (j : ℕ) :
    slot r (j + period r) = slot r j := by
  have hsmall : ∀ k ≤ 15, 2 ^ (15-k) * 3 ^ period k % (2^16) =
      2 ^ (15-k) % (2^16) := by decide +kernel
  have hc := (ZMod.natCast_eq_natCast_iff _ _ (2^16)).mpr
    (show 2 ^ (15-r) * 3 ^ period r ≡ 2 ^ (15-r) [MOD 2^16] from hsmall r hr)
  push_cast at hc
  rw [slot, slot, ← Nat.add_assoc, pow_add (3 : Ring16) (r+j), mul_comm (3 ^ (r+j) : Ring16),
    ← mul_assoc, hc]

theorem slot_mod {r : ℕ} (hr : r ≤ 15) (j : ℕ) :
    slot r (j % period r) = slot r j := by
  have h (m : ℕ) : slot r (j % period r + period r * m) = slot r (j % period r) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, slot_period hr, ih]
  exact (h (j / period r)).symm.trans (congrArg (slot r) (Nat.mod_add_div j (period r)))

def address (r j : ℕ) := 2 ^ (14 - r) * 3 ^ (r + j) % (2 ^ 16)

theorem slot_step {r : ℕ} (hr : r < 15) (i j : ℕ) :
    coef (r+1) i (slot (r+1) j) =
      (coef r i (slot r (j+1)) + prev r i (slot r (j+1)) +
        ZMod.stdAddChar (address r j : Ring16) *
          (coef r i (slot r j) - prev r i (slot r j))) / 2 := by
  have hx : (address r j : Ring16) = 2 ^ (14-r) * 3 ^ (r+j) := by
    rw [address, ZMod.natCast_mod]
    push_cast
    rfl
  have h₁ : slot (r+1) j = 3 * (address r j : Ring16) := by
    rw [slot, hx, show 15-(r+1) = 14-r by omega, show r+1+j = r+j+1 by omega,
      pow_succ (3 : Ring16) (r+j)]
    ring
  have h₂ : (2 : Ring16) * address r j = slot r j := by
    rw [slot, hx, show 15-r = 14-r+1 by omega, pow_succ' (2 : Ring16) (14-r), mul_assoc]
  have h₃ : (2 : Ring16) * (3 * address r j) = slot r (j+1) := by
    rw [mul_left_comm, h₂, slot, slot, ← Nat.add_assoc, pow_succ (3 : Ring16) (r+j)]
    ring
  rw [h₁, step, h₃, h₂]

private theorem conj_coef (r i : ℕ) (x : Ring16) :
    coef r i (-x) = starRingEnd ℂ (coef r i x) := by
  simp only [coef, neg_mul, AddChar.map_neg_eq_conj, map_mul, map_inv₀, map_pow,
    map_ofNat, map_sum, Complex.conj_ofReal]

private theorem exhaust {A : Type} [CommRing A] [Fintype Aˣ] [DecidableEq A]
    {n : ℕ} {f : ℕ → A} (hu : ∀ j, IsUnit (f j)) (hneg : ∀ j k, -f j ≠ f k)
    (hi : Set.InjOn f (range n)) (hcard : Fintype.card Aˣ = n + n) {x : A} (hx : IsUnit x) :
    ∃ j < n, x = f j ∨ x = -f j := by
  let S := (range n).image f
  let T := univ.image (fun y : Aˣ => (y : A))
  have hdis : Disjoint S (S.image Neg.neg) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv,he⟩ := mem_image.mp hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    exact hneg k j he
  have hT (y : A) (hy : IsUnit y) : y ∈ T := by
    exact mem_image.mpr ⟨hy.unit, mem_univ _, hy.unit_spec⟩
  have hsub : S ∪ S.image Neg.neg ⊆ T := by
    intro y hy
    rcases mem_union.mp hy with h | h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact hT _ (hu j)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact hT _ (hu j).neg
  have he : S ∪ S.image Neg.neg = T := by
    apply eq_of_subset_of_card_le hsub
    rw [card_union_of_disjoint hdis, card_image_of_injective S neg_injective,
      show S.card = n from (card_image_iff.mpr hi).trans (card_range _)]
    unfold T
    refine card_image_le.trans ?_
    rw [card_univ, hcard]
  have hm := hT _ hx
  rw [← he] at hm
  rcases mem_union.mp hm with h | h
  · obtain ⟨j,hj,he⟩ := mem_image.mp h
    exact ⟨j,mem_range.mp hj,Or.inl he.symm⟩
  obtain ⟨v,hv,he⟩ := mem_image.mp h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact ⟨j,mem_range.mp hj,Or.inr he.symm⟩

theorem coord_exists {x : Ring16} (hx : IsUnit x) :
    ∃ j < 16384, x = slot 15 j ∨ x = -slot 15 j := by
  have hslot (j : ℕ) : slot 15 j = 3 ^ (15+j) := by simp [slot]
  have hu (j : ℕ) : IsUnit (slot 15 j) := by rw [hslot]; exact (three_unit _).pow _
  have hneg (j k : ℕ) : -slot 15 j ≠ slot 15 k := by
    rw [hslot,hslot]
    simpa only [one_mul] using no_neg_order (by decide : 3 ≤ 16) 1 isUnit_one (15+j) (15+k)
  have hi : Set.InjOn (slot 15) (range 16384) := by
    intro j hj k hk he
    have ho : orderOf (3 : Ring16) = 16384 := order_three (by decide : 3 ≤ 16)
    have hf : IsOfFinOrder (3 : Ring16) := orderOf_ne_zero_iff.mp (by rw [ho]; decide)
    rw [hslot, hslot, pow_add, pow_add] at he
    have hm := hf.pow_inj_mod.mp (((three_unit 16).pow 15).mul_left_cancel he)
    rwa [ho, Nat.mod_eq_of_lt (mem_range.mp hj), Nat.mod_eq_of_lt (mem_range.mp hk)] at hm
  refine exhaust hu hneg hi ?_ hx
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by decide)]
  decide

theorem energy_shift {x : Ring16} (hx : IsUnit x) (i : ℕ) :
    ∃ j < 16384, ∀ l : ℕ,
      ‖U 15 i (x * 3 ^ l)‖ = ‖coef 15 i (slot 15 (j + l))‖ := by
  obtain ⟨j, hj, he⟩ := coord_exists hx
  refine ⟨j, hj, fun l => ?_⟩
  have hs : slot 15 (j+l) = slot 15 j * 3 ^ l := by
    rw [slot, slot, ← Nat.add_assoc, pow_add (3 : Ring16) (15+j), mul_assoc]
  rw [← final, hs]
  rcases he with rfl | rfl
  · rfl
  rw [neg_mul, conj_coef, Complex.norm_conj]

end
end CollatzLocal.Narrow.Orbit
end
