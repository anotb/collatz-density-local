module

public import Level.Count.Word.Append
import Level.FormA.VdC

/-!
# A composable certificate for inverse masks

A first table covers a cycle of powers of two by intervals. Each later
table fixes its low trits and writes each possible next group of trits.
The verifier constructs binary words with their exact lengths and weights.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header
open Finset CollatzPosDens.Level.FixedTime

/-- The last position is free. The positions of a mark of weight 1 and two
successive marks of weight 3 and 9, for example, are strictly decreasing. -/
def Realizes (D r p x : ℕ) : Prop :=
  ∃ w : BWord, w.length = D ∧ ones w = r ∧ numerator w ≡ x [MOD 3 ^ p]

def Full (D r p : ℕ) : Prop := ∀ x : ℕ, ¬3 ∣ x → Realizes D r p x

def Writes (D r k h z : ℕ) : Prop :=
  ∀ i < 3 ^ h, Realizes D r (k + h) (z + 3 ^ k * i)

variable {D R d g k h z p x y : ℕ}

private theorem zeros (t : ℕ) : numerator (List.replicate t false) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ, numerator, ih]

private theorem no_marks (t : ℕ) : List.count true (List.replicate t false) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ, List.count_cons_of_ne (by decide : false ≠ true), ih]

theorem Realizes.congr (a : Realizes D R p x) (he : x ≡ y [MOD 3 ^ p]) :
    Realizes D R p y := by
  obtain ⟨w, hl, hw, hm⟩ := a
  exact ⟨w, hl, hw, hm.trans he⟩

theorem Realizes.pad (a : Realizes D R p x) (hle : D ≤ d) : Realizes d R p x := by
  obtain ⟨w, hl, hw, hm⟩ := a
  refine ⟨List.replicate (d - D) false ++ w, ?_, ?_, ?_⟩
  · simpa [hl] using Nat.sub_add_cancel hle
  · simpa [ones, no_marks] using hw
  · simpa [Joined.append_value, zeros, ones, no_marks] using hm

theorem Realizes.shift (a : Realizes D R p x) (t : ℕ) :
    Realizes (D + t) R p (x * 2 ^ t) := by
  obtain ⟨w, hl, hw, hm⟩ := a
  refine ⟨w ++ List.replicate t false, by simp [hl], ?_, ?_⟩
  · simpa [ones, no_marks] using hw
  · rw [Joined.append_value, zeros, List.length_replicate, mul_zero, add_zero, mul_comm]
    exact hm.mul_right _

/-- Multiplication by a prescribed power of two just changes the starting
point of the cycle of unit residues. -/
theorem cycle (j b : ℕ) (hx : ¬3 ∣ x) :
    ∃ e < 2 * 3 ^ j, 2 ^ b * 2 ^ e ≡ x [MOD 3 ^ (j + 1)] := by
  obtain ⟨u, hu⟩ : IsUnit (2 : ZMod (3 ^ (j + 1))) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ (j + 1))).2
      (Nat.Coprime.pow_right _ (by norm_num))
  obtain ⟨v, hv⟩ : IsUnit (x : ZMod (3 ^ (j + 1))) :=
    (ZMod.isUnit_iff_coprime _ _).2
      (Nat.Coprime.pow_right (j+1) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hx).symm)
  have ho : orderOf u = 2 * 3 ^ j := by
    rw [← orderOf_units, hu, CollatzPosDens.Level.DesignP.orderOf_two]
  have ht : Subgroup.zpowers u = ⊤ := by
    rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, ho, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_three]
    exact Nat.mul_comm _ _
  have hh : (u ^ b)⁻¹ * v ∈ Subgroup.zpowers u := by
    rw [ht]
    exact Subgroup.mem_top _
  obtain ⟨e, he, hp⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hh)
  rw [mem_range, ho] at he
  have hprod : u ^ b * u ^ e = v := by rw [hp, mul_inv_cancel_left]
  refine ⟨e, he, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← hu, ← hv,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hprod]

private theorem subtract_unit (hx : ¬3 ∣ x) (hR : 0 < R) (a : ℕ) (hp : R ≤ p) :
    ∃ t : ℕ, ¬3 ∣ t ∧ t + 3 ^ R * a ≡ x [MOD 3 ^ p] := by
  have hd : 3 ^ R * a ≤ 3 ^ p * a + x :=
    (Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide) hp)).trans (Nat.le_add_right _ _)
  have hh : 3 ^ p * a + x - 3 ^ R * a + 3 ^ R * a ≡ x [MOD 3 ^ p] := by
    rw [Nat.sub_add_cancel hd]
    exact Nat.ModEq.modulus_mul_add
  refine ⟨_, fun ht => hx ((hh.dvd_iff (dvd_pow_self 3 (by omega))).mp
    (dvd_add ht (dvd_mul_of_dvd_left (dvd_pow_self _ hR.ne') _))), hh⟩

private theorem upper_digits (hxy : x ≡ y [MOD 3 ^ p]) (h : ℕ) :
    ∃ i < 3 ^ h, x + 3 ^ p * i ≡ y [MOD 3 ^ (p + h)] := by
  have hle : x ≤ 3 ^ (p + h) * x + y :=
    (Nat.le_mul_of_pos_left x (by positivity : 0 < 3 ^ (p + h))).trans (Nat.le_add_right _ _)
  have hd : 3 ^ (p + h) * x + y ≡ y [MOD 3 ^ (p + h)] := Nat.ModEq.modulus_mul_add
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_exists_eq_add hle).mp
    (hxy.trans (hd.of_dvd (pow_dvd_pow _ (Nat.le_add_right _ _))).symm)
  refine ⟨i % 3 ^ h, Nat.mod_lt _ (by positivity), Nat.ModEq.trans ?_ hd⟩
  rw [hi, pow_add]
  exact ((Nat.mod_modEq _ _).mul_left' _).add_left _

/-- Extending a table pays for the width and the odd count of the new
block. The carry into its low digits is unrestricted. -/
theorem combine (hR : 0 < R) (a : Full D R (R + k)) (b : Writes d g k h z) :
    Full (D + d) (R + g) (R + k + h) := by
  intro t ht
  obtain ⟨x, hx, he⟩ := subtract_unit ht hR z (Nat.le_add_right R k)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R + k ≠ 0)
  obtain ⟨e, _, hm⟩ := cycle j d hx
  rw [Nat.succ_eq_add_one] at hj
  rw [← hj] at hm
  obtain ⟨u, hu, hu', ha⟩ := a (2 ^ e) (fun h2 => by
    have h3 := (Nat.prime_three.dvd_of_dvd_pow h2)
    exact (by decide : ¬3 ∣ 2) h3)
  have hl := (((ha.mul_left (2 ^ d)).trans hm).add_right (3 ^ R * z)).trans he
  obtain ⟨i, hi, hi'⟩ := upper_digits hl h
  obtain ⟨v, hv, hv', hb⟩ := b i hi
  refine ⟨u ++ v, by simp [hu,hv], by simp [ones] at hu' hv' ⊢; omega, ?_⟩
  rw [Joined.append_value, hv, hu']
  refine Nat.ModEq.trans ?_ hi'
  rw [Nat.add_assoc (2 ^ d * numerator u), pow_add 3 R k, mul_assoc (3 ^ R) (3 ^ k),
    ← mul_add (3 ^ R), Nat.add_assoc R k h, pow_add 3 R (k+h)]
  exact (hb.mul_left' _).add_left _

end CollatzLocal.Fold.Header
end
