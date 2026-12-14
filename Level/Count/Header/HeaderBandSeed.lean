module

public import Level.Count.Header.HeaderBandProof
public import Level.Count.Header.HeaderBandData
public import Level.Count.Comparison.CompactWide

/-!
# Starting with 114 odd inversions

The final 111 marks lie in a shifted interval of length 3^152. Their
common low eleven digits permit a three-mark prefix covering fourteen
digits. Each leading digit gets the product of the two counts.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header
open Finset CollatzLocal.Narrow CollatzPosDens.Level.FixedTime

theorem Band.Checked.patch {d r k h A B X n : ℕ}
    (a : Band.Checked A B (3 ^ k) X d r 0 1 n) (hlen : B = A + 3 ^ (k + h)) :
    Patch d r k h n := by
  let L := 3 ^ (k + h)
  let T := Band.region A B (3 ^ k) X d r 0 1
  let f (w : BWord) := numerator w % L / 3 ^ k
  have ht (w : BWord) (hw : w ∈ T) : w ∈ layer d r ∧ A ≤ numerator w ∧
      numerator w < A + L ∧ numerator w % 3 ^ k = X := by
    simpa only [one_mul, zero_add, hlen, L] using Band.mem_region.mp hw
  have hv (w : BWord) (hw : w ∈ T) : numerator w % L = X + 3 ^ k * f w := by
    have hm : numerator w % L % 3 ^ k = X := by
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_add_right k h))]
      exact (ht w hw).2.2.2
    unfold f
    rw [← hm, Nat.mod_add_div]
  have hi : Set.InjOn f ↑T := by
    intro u hu v hv' e
    obtain ⟨hu₁, hu₂, hu₃, _⟩ := ht u hu
    obtain ⟨hv₁, hv₂, hv₃, _⟩ := ht v hv'
    have he : numerator u ≡ numerator v [MOD L] := by
      change numerator u % L = numerator v % L
      rw [hv u hu, hv v hv', e]
    have hs : numerator u - A ≡ numerator v - A [MOD L] := by
      apply Nat.ModEq.add_left_cancel' A
      rwa [Nat.add_sub_of_le hu₂, Nat.add_sub_of_le hv₂]
    have hs' := hs.eq_of_lt_of_lt (by omega) (by omega)
    have hn : numerator u = numerator v := by omega
    rw [as_class, as_class] at hn
    obtain ⟨lu, ru⟩ := mem_layer.mp hu₁
    obtain ⟨lv, rv⟩ := mem_layer.mp hv₁
    exact FourRoute.classNum_inj (lu.trans lv.symm) (ru.trans rv.symm) hn
  refine ⟨X, T.image f, by rw [card_image_of_injOn hi]; exact a.sound (by decide), ?_⟩
  intro b hb
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
  obtain ⟨lw, rw'⟩ := mem_layer.mp (ht w hw).1
  refine ⟨?_, w, lw, rw', ?_⟩
  · apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ k)).mpr
    rw [mul_comm, ← pow_add]
    exact Nat.mod_lt _ (by positivity)
  · rw [← hv w hw]
    exact (Nat.mod_modEq _ _).symm

theorem support114 :
    Support 846 114 41
      2086940214426410879076929400667441140213802487494862683991484086987190612 := by
  have a := Full.support (R := 3) (p := 11) (by decide) Compact.full600
  have b := Band.Checked.patch (k := 11) (h := 141) Band.interval (by decide +kernel)
  exact a.extend (p := 41) b (by decide) (by decide)

variable {G : Finset ℕ}

theorem seed114 {D : ℕ} (hd : 846 ≤ D)
    (hg : 138 * 3 ^ 559 ≤ 10000 * G.card)
    (hG : ∀ y ∈ G, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739)
    (i : ℕ) (hi : i = 1 ∨ i = 2) :
    1041 * bad G 600 114 D i ≤ 1040 * 3 ^ (600 + 114 - 1) := by
  have h := native_bound
    (a := 1308982066009466638238882209356222760515781612317493182994590234844)
    (b := 3 ^ 141) (c := 1041) (by decide) (support114.pad hd) hG hg
    (by decide +kernel) (by decide +kernel) hi (by decide +kernel)
  rw [show 1041 - 1 = 1040 by decide] at h
  exact h

theorem deficit114
    (hg : 138 * 3 ^ 559 ≤ 10000 * G.card)
    (hG : ∀ y ∈ G, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) :
    Deficit G 600 114 1122 90 := by
  have hpow : 1040 ^ 65536 * 2 ^ 90 ≤ 1041 ^ 65536 := by decide +kernel
  intro i hi
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 1041 ^ 65536)
  let a := bad G 600 114 1122 i
  let b := 3 ^ (600 + 114 - 1)
  calc
    _ = (1041 * a) ^ 65536 * 2 ^ 90 := by rw [mul_pow, mul_assoc]
    _ ≤ (1040 * b) ^ 65536 * 2 ^ 90 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (seed114 (D := 1122) (by decide) hg hG i hi) _)
    _ = (1040 ^ 65536 * 2 ^ 90) * b ^ 65536 := by rw [mul_pow, mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hpow

end CollatzLocal.Fold.Header
end
