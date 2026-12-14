module

public import Level.Count.Shift.Shift
public import Level.Count.Selection.ProfileProduct

/-!
# Lifting a mixed move through two binary windows

A negative inverse of the ternary modulus turns the displacement of
a word into the desired binary change. A fixed low move contributes
one carry to the upper window. Translation by that carry permutes the
whole upper cube.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset

private theorem mixed_coprime (r m : ℕ) : Nat.Coprime (3 ^ (r + 1)) (2 ^ m) :=
  ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _

theorem mixed_unit (r : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ u : ℤ, u % 2 = 1 ∧ (3 : ℤ) ^ (r + 1) * u ≡ -1 [ZMOD 2 ^ m] := by
  obtain ⟨t,ht⟩ := Int.mod_coprime (mixed_coprime r m)
  push_cast at ht
  have hu : (3 : ℤ) ^ (r + 1) * (-t) ≡ -1 [ZMOD 2 ^ m] := by
    rw [mul_neg]
    exact ht.neg
  have h₂ := hu.of_dvd (dvd_pow_self (2 : ℤ) hm.ne')
  have h₃ := (by decide : (3 : ℤ) ≡ 1 [ZMOD 2]).pow (r + 1)
  rw [one_pow] at h₃
  have ho := (h₃.mul_right (-t)).symm.trans h₂
  rw [one_mul] at ho
  exact ⟨-t, ho.eq.trans (by decide), hu⟩

theorem mixed_congr {m r : ℕ} {u : ℤ} (hu : (3 : ℤ) ^ (r + 1) * u ≡ -1 [ZMOD 2 ^ m])
    {A H X Y : ℕ} (ha : 2 ^ m ∣ A) (hh : A ≡ H [MOD 3 ^ (r + 1)])
    (hv : (X : ℤ) + u * H ≡ Y [ZMOD 2 ^ m]) :
    (A : ℤ) ≡ H + 3 ^ (r + 1) * ((Y : ℤ) - X) [ZMOD 2 ^ m * 3 ^ (r + 1)] := by
  have hp : ((2 : ℤ) ^ m).natAbs.Coprime ((3 : ℤ) ^ (r + 1)).natAbs := by
    rw [Int.natAbs_pow, Int.natAbs_pow]
    exact (mixed_coprime r m).symm
  apply (Int.modEq_and_modEq_iff_modEq_mul hp).mp
  constructor
  · have hd : 2 ^ m ∣ (A : ℤ) := by exact_mod_cast ha
    have h₁ := hv.symm.sub_right (X : ℤ)
    rw [add_sub_cancel_left] at h₁
    have h₂ := hu.mul_right (H : ℤ)
    rw [mul_assoc, neg_one_mul] at h₂
    have hz := ((h₁.mul_left _).trans h₂).add_left (H : ℤ)
    rw [add_neg_cancel] at hz
    exact hd.modEq_zero_int.trans hz.symm
  rw [Int.modEq_add_modulus_mul_iff]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr hh

private noncomputable def carryMap (h : ℕ) (q : ℤ) (t : ℕ) : ℕ :=
  ((t : ZMod (2 ^ h)) + q).val

private theorem carry_congr (h : ℕ) (q : ℤ) (t : ℕ) :
    (t : ℤ) + q ≡ carryMap h q t [ZMOD 2 ^ h] := by
  have hc : (t : ℤ) + q ≡ carryMap h q t [ZMOD ((2 ^ h : ℕ) : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, carryMap, ZMod.natCast_zmod_val]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc

private theorem carry_bij (h : ℕ) (q : ℤ) :
    Set.BijOn (carryMap h q) ↑(range (2 ^ h)) ↑(range (2 ^ h)) := by
  have hm (w : ℤ) (t : ℕ) : carryMap h w t ∈ range (2 ^ h) := mem_range.mpr (ZMod.val_lt _)
  have hi (w : ℤ) (t : ℕ) (ht : t ∈ range (2 ^ h)) :
      carryMap h (-w) (carryMap h w t) = t := by
    rw [carryMap, carryMap, ZMod.natCast_zmod_val, Int.cast_neg, add_neg_cancel_right]
    exact ZMod.val_natCast_of_lt (mem_range.mp ht)
  refine ⟨fun _ _ => hm _ _, ?_, ?_⟩
  · intro t ht u hu he
    exact (hi q t ht).symm.trans (by rw [he, hi q u hu])
  intro t ht
  exact ⟨carryMap h (-q) t, hm _ _, by simpa only [neg_neg] using hi (-q) t ht⟩

theorem lift_offset {l x y : ℕ} (h : ℕ) {v : ℤ} (hv : (x : ℤ) + v ≡ y [ZMOD 2 ^ l]) :
    ∃ f : ℕ → ℕ, Set.BijOn f ↑(range (2 ^ h)) ↑(range (2 ^ h)) ∧
      ∀ (s t : ℕ) (w : ℤ), (s : ℤ) + w ≡ t [ZMOD 2 ^ h] →
        (Gauss.pack l (x,s) : ℤ) + (v + 2 ^ l * w) ≡
          Gauss.pack l (y,f t) [ZMOD 2 ^ (l + h)] := by
  obtain ⟨q,hq⟩ := Int.modEq_iff_add_fac.mp hv.symm
  refine ⟨carryMap h q, carry_bij h q, ?_⟩
  intro s t w hw
  have hm := ((hw.add_right q).trans (carry_congr h q t)).mul_left' (c := (2 : ℤ) ^ l)
  have he : (x : ℤ) + 2 ^ l * s + (v + 2 ^ l * w) = y + 2 ^ l * ((s : ℤ) + w + q) := by
    linarith only [hq]
  simp only [Gauss.pack, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_add, he]
  exact hm.add_left _

end CollatzLocal.Narrow.LiftReplay
end
