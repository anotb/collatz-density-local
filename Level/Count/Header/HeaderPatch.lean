module

public import Level.Count.Header.HeaderCount

/-!
# Multiplying support bounds

The old block is identified by the low digits. The newly appended
block is then identified by its next digits, independent of every carry.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header
open Finset CollatzPosDens.Level.FixedTime

/-- The low k digits may be fixed at any common center z. -/
def Patch (D g k h m : ℕ) : Prop :=
  ∃ (z : ℕ) (B : Finset ℕ), m ≤ B.card ∧
    ∀ j ∈ B, j < 3 ^ h ∧ Realizes D g (k + h) (z + 3 ^ k * j)

variable {D R p n d g k h m z : ℕ}

theorem Full.support (hR : 0 < R) (ha : Full D R (R + p)) :
    Support D R p (3 ^ (R + p - 1)) := by
  intro i hi
  let f (u : ℕ) := i + 3 * u
  refine ⟨(range (3 ^ (R + p - 1))).image f, ?_, ?_⟩
  · have hf : Function.Injective f := by
      intro a b hab
      unfold f at hab
      omega
    rw [card_image_of_injective _ hf, card_range]
  · intro b hb
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
    have hlt := mem_range.mp hu
    have hv : f u % 3 = i := by unfold f; omega
    refine ⟨?_, hv, ha (f u) (by omega)⟩
    have h3 : 3 ^ (R + p) = 3 * 3 ^ (R + p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [h3]
    unfold f
    omega

theorem Writes.patch (ha : Writes D g k h z) : Patch D g k h (3 ^ h) :=
  ⟨z, range (3 ^ h), (card_range _).symm.le, fun _ hj => ⟨mem_range.mp hj, ha _ (mem_range.mp hj)⟩⟩

private theorem digit (d : ℕ) {i : ℕ} (hi : i = 1 ∨ i = 2) :
    ∃ j, (j = 1 ∨ j = 2) ∧ 2 ^ d * j ≡ i [MOD 3] := by
  obtain ⟨e, he, hpow⟩ := cycle 0 d (by omega : ¬3 ∣ i)
  refine ⟨2 ^ e, ?_, hpow⟩
  norm_num at he
  interval_cases e <;> decide

private theorem recover {x y u v : ℕ}
    (hu : u ≡ z [MOD 3 ^ k]) (hv : v ≡ z [MOD 3 ^ k])
    (he : 2 ^ d * x + 3 ^ R * u ≡ 2 ^ d * y + 3 ^ R * v [MOD 3 ^ (R + k + h)]) :
    x ≡ y [MOD 3 ^ (R + k)] := by
  have e := he.of_dvd (pow_dvd_pow 3 (Nat.le_add_right (R+k) h))
  have hz : 3 ^ R * u ≡ 3 ^ R * v [MOD 3 ^ (R+k)] := by
    rw [pow_add]
    exact (hu.trans hv.symm).mul_left' _
  exact Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow_left _).pow_right d)
    (Nat.ModEq.add_right_cancel hz e)

/-- Subtracting one specific old word is legitimate after recovering its
index. No high trits of the old word need to be checked. -/
theorem Support.extend (a : Support D R k n) (b : Patch d g k h m)
    (hR : 0 < R) (hp : k + h = g + p) :
    Support (D + d) (R + g) p (n * m) := by
  intro i hi
  obtain ⟨j, hj, hj'⟩ := digit d hi
  obtain ⟨A, ha, hu⟩ := a j hj
  obtain ⟨t, B, hb, hv⟩ := b
  choose! u lu ru eu using fun a ha' => (hu a ha').2.2
  choose! v lv rv ev using fun b hb' => (hv b hb').2
  let P := 3 ^ (R + k + h)
  let H (x y : ℕ) := 2 ^ d * numerator (u x) + 3 ^ R * numerator (v y)
  let f (w : ℕ × ℕ) := H w.1 w.2 % P
  have hvl (y : ℕ) (hy : y ∈ B) : numerator (v y) ≡ t [MOD 3 ^ k] :=
    ((ev y hy).of_dvd (pow_dvd_pow 3 (Nat.le_add_right k h))).trans
      (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _))
  have inj : Set.InjOn f ↑(A ×ˢ B) := by
    intro a ha' b hb' he
    obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha'
    obtain ⟨hb₁, hb₂⟩ := mem_product.mp hb'
    have heq : H a.1 a.2 ≡ H b.1 b.2 [MOD 3 ^ (R + k + h)] := he
    unfold H at heq
    have hrec := recover (hvl _ ha₂) (hvl _ hb₂) heq
    have hfst := ((eu _ ha₁).symm.trans (hrec.trans (eu _ hb₁))).eq_of_lt_of_lt
      (hu _ ha₁).1 (hu _ hb₁).1
    rw [hfst, Nat.add_assoc R k h, pow_add 3 R] at heq
    have es := Nat.ModEq.mul_left_cancel' (by positivity : 3 ^ R ≠ 0)
      (Nat.ModEq.add_left_cancel' _ heq)
    have ey := (ev _ ha₂).symm.trans (es.trans (ev _ hb₂))
    rw [pow_add] at ey
    have eh := Nat.ModEq.mul_left_cancel' (by positivity : 3 ^ k ≠ 0)
      (Nat.ModEq.add_left_cancel' _ ey)
    exact Prod.ext hfst (eh.eq_of_lt_of_lt (hv _ ha₂).1 (hv _ hb₂).1)
  refine ⟨(A ×ˢ B).image f, ?_, ?_⟩
  · rw [card_image_of_injOn inj, card_product]
    exact Nat.mul_le_mul ha hb
  intro x hx
  obtain ⟨⟨l,w⟩, he, rfl⟩ := mem_image.mp hx
  obtain ⟨hl, hw⟩ := mem_product.mp he
  have hn : R + g + p = R + k + h := by omega
  rw [hn]
  have ff : f (l,w) ≡ H l w [MOD 3 ^ (R+k+h)] := Nat.mod_modEq _ _
  refine ⟨Nat.mod_lt _ (by positivity), ?_, ?_⟩
  · have hd : 3 ∣ 3 ^ R * numerator (v w) :=
      dvd_mul_of_dvd_left (dvd_pow_self _ hR.ne') _
    have hr := (eu l hl).of_dvd (dvd_pow_self 3 (by omega : R+k ≠ 0))
    have hu' : l ≡ j [MOD 3] := (hu l hl).2.1.trans (Nat.mod_eq_of_lt (by omega : j < 3)).symm
    have hi' : f (l,w) ≡ i [MOD 3] :=
      (ff.of_dvd (dvd_pow_self 3 (by omega))).trans
        ((Nat.add_modEq_left_iff.mpr hd).trans (((hr.trans hu').mul_left _).trans hj'))
    exact (show f (l,w) % 3 = i % 3 from hi').trans (Nat.mod_eq_of_lt (by omega))
  · refine ⟨u l ++ v w, by simp [lu _ hl,lv _ hw], ?_, ?_⟩
    · have h₁ := ru _ hl
      have h₂ := rv _ hw
      simp [ones] at h₁ h₂ ⊢
      omega
    · rw [Joined.append_value, lv _ hw, ru _ hl]
      exact ff.symm

end CollatzLocal.Fold.Header
end
