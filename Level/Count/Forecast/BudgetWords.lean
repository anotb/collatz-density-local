module

public import Level.Count.Header.HeaderBase
public import Level.Count.Forecast.BudgetPower
import Mathlib.Data.Int.ModEq

/-!
# A 13-odd-step inverse block

Complete any ordered set of at most eight low marks with a unit
header. The numerator is then bounded before reducing by 3^14.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Block

open Finset CollatzPosDens.Level.FixedTime CollatzLocal.Fold
open Route.Moment (Marks)

def coeff (i : ℕ) : ℤ := 3 ^ (12 - i)

def Shift (D z y : ℕ) (a : ℤ) : Prop :=
  ∃ w : BWord, w.length = D ∧ ones w = 13 ∧
    (numerator w : ℤ) + 3 ^ 13 * y + 3 ^ 14 * a = 2 ^ D * z

def Small (m z y : ℕ) (t h : ℤ) : Prop :=
  Shift (m + 91) z y t ∧ 0 ≤ h ∧ h ≤ 3 ^ 14 * 2 ^ (m + 72) ∧
    h + 3 ^ 13 * y + 3 ^ 14 * t = 2 ^ (m + 91) * z

theorem zeros (t : ℕ) :
    numerator (List.replicate t false) = 0 ∧ ones (List.replicate t false) = 0 := by
  induction t with
  | zero => simp [numerator]
  | succ t ih =>
    simp only [List.replicate_succ, numerator, ih.1]
    simpa [ones] using ih.2

theorem pad_word (w : BWord) (D : ℕ) (h : w.length ≤ D) :
    ∃ u : BWord, u.length = D ∧ ones u = ones w ∧ numerator u = numerator w := by
  let a := List.replicate (D - w.length) false
  have ha : a.length = D - w.length := List.length_replicate
  have he : numerator a = 0 ∧ ones a = 0 := zeros _
  refine ⟨a ++ w, by rw [List.length_append, ha, Nat.sub_add_cancel h], ?_, ?_⟩
  · rw [show ones (a ++ w) = ones a + ones w by simp [ones], he.2, zero_add]
  rw [Joined.append_value, he.1, he.2, mul_zero, zero_add, pow_zero, one_mul]

theorem low_word {m j : ℕ} {v : ℤ} (hj : j ≤ 13) (h : Marks coeff m j v) :
    ∃ w : BWord, w.length = m ∧ ones w = j ∧ (3 : ℤ) ^ (13 - j) * numerator w = v := by
  induction j generalizing m v with
  | zero =>
    obtain ⟨_, _, _, rfl⟩ := h
    exact ⟨List.replicate m false, List.length_replicate, (zeros m).2, by simp [(zeros m).1]⟩
  | succ j ih =>
    obtain ⟨f, hf, ho, rfl⟩ := h
    have hshort : Marks coeff (f j) j (∑ i ∈ range j, coeff i * 2 ^ f i) :=
      ⟨f, fun i hi => ho i j hi (Nat.lt_succ_self _),
        fun i k hik hk => ho i k hik (Nat.lt_succ_of_lt hk), rfl⟩
    obtain ⟨u, hu, hones, hm⟩ := ih (by omega) hshort
    obtain ⟨w, hw, hw', he⟩ := pad_word (true :: u) m (by
      rw [List.length_cons, hu]
      exact hf _ (Nat.lt_succ_self _))
    refine ⟨w, hw, ?_, ?_⟩
    · rw [hw']
      simp [ones] at hones ⊢
      omega
    rw [he, numerator, hu, sum_range_succ, ← hm, coeff,
      show 13 - j = 12 - j + 1 by omega,
      show 13 - (j + 1) = 12 - j by omega, pow_succ]
    push_cast
    ring

/-- A ternary unit remains a unit after the specified low tail is removed. -/
theorem shifted_residue {z a : ℕ} (hz : ¬3 ∣ z) (ha : 3 ∣ a) (D m : ℕ) :
    ∃ x : ℕ, ¬3 ∣ x ∧ 2 ^ m * x + a ≡ 2 ^ D * z [MOD 3 ^ 14] := by
  let b := 3 ^ 14 * a + 2 ^ D * z - a
  have hb : b + a ≡ 2 ^ D * z [MOD 3 ^ 14] := by
    unfold b
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.ModEq.modulus_mul_add
  have hu : ¬3 ∣ 2 ^ D * z := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    exact hz h
  have hb' : ¬3 ∣ b := fun h => hu ((hb.dvd_iff (by decide : 3 ∣ 3 ^ 14)).mp (dvd_add h ha))
  obtain ⟨e, _, he⟩ := Header.cycle 13 m hb'
  exact ⟨2 ^ e, fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h),
    (he.add_right a).trans hb⟩

/-- Five slots use the 91-position header. All other cases need at
most 67 positions before leading zeros are inserted. -/
theorem header (h₅ : Header.Full 91 5 14) (h₆ : Header.Full 60 6 14)
    {k x : ℕ} (hk : 5 ≤ k) (hk' : k ≤ 13) (hx : ¬3 ∣ x) :
    ∃ w : BWord, w.length = 91 ∧ ones w = k ∧ numerator w ≡ x [MOD 3 ^ 14] ∧
      numerator w ≤ (2 ^ 72 - 1) * 3 ^ 14 := by
  by_cases h5 : k = 5
  · subst k
    obtain ⟨w, hw, ho, he⟩ := h₅ x hx
    have hb := numerator_bound w
    rw [hw, ho] at hb
    exact ⟨w, hw, ho, he, by omega⟩
  let v := List.replicate (k - 6) true
  have hv : v.length = k - 6 := List.length_replicate
  have hv' : ones v = k - 6 := by simp [v, ones]
  obtain ⟨t, ht, hh⟩ := shifted_residue (a := 3 ^ 6 * numerator v) hx
    (dvd_mul_of_dvd_left (by decide) _) 0 v.length
  rw [pow_zero, one_mul] at hh
  obtain ⟨u, hu, ho, he⟩ := h₆ t ht
  have hlen : (u ++ v).length ≤ 67 := by rw [List.length_append, hu, hv]; omega
  have hw : ones (u ++ v) = k := by
    rw [show ones (u ++ v) = ones u + ones v by simp [ones], ho, hv']
    omega
  obtain ⟨w, hw', hones, hval⟩ := pad_word (u ++ v) 91 (by omega)
  refine ⟨w, hw', hones.trans hw, ?_, ?_⟩
  · rw [hval, Joined.append_value, ho]
    exact ((he.mul_left _).add_right _).trans hh
  rw [hval]
  have hb := numerator_bound (u ++ v)
  rw [hw] at hb
  have hc := hb.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hk')
    (Nat.pow_le_pow_right (by decide : 0 < 2) hlen))
  have hd := Nat.le_mul_of_pos_left (numerator (u ++ v) + 2 ^ (u ++ v).length)
    (by positivity : 0 < 2 ^ k)
  exact (Nat.le_add_right _ _).trans (hd.trans (hc.trans (by decide +kernel)))

private theorem bound_aux {M u w : ℕ} (hu : u ≤ (2 ^ 72 - 1) * 3 ^ 14)
    (hw : w ≤ 3 ^ 14 * M) :
    M * u + w ≤ 3 ^ 14 * (M * 2 ^ 72) := by
  have hh := Nat.mul_le_mul_left M hu
  omega

private theorem make_small {z y m : ℕ} {w : BWord} (hlen : w.length = m + 91)
    (hones : ones w = 13)
    (hd : numerator w + 3 ^ 13 * y ≡ 2 ^ (m + 91) * z [MOD 3 ^ 14])
    (hbound : numerator w ≤ 3 ^ 14 * 2 ^ (m + 72)) :
    ∃ t : ℤ, Small m z y t (numerator w) := by
  have hd' : (numerator w : ℤ) + 3 ^ 13 * y ≡ 2 ^ (m + 91) * z
      [ZMOD (3 : ℤ) ^ 14] := by exact_mod_cast hd
  obtain ⟨t, ht⟩ := hd'.dvd
  have ht' : (numerator w : ℤ) + 3 ^ 13 * y + 3 ^ 14 * t = 2 ^ (m + 91) * z := by
    rw [← ht]
    abel
  exact ⟨t, ⟨w, hlen, hones, ht'⟩, Int.natCast_nonneg _, by exact_mod_cast hbound, ht'⟩

-- The low marks and the header are joined before applying the integer bound.
set_option maxHeartbeats 1000000 in
/-- One physical row realizes the desired low numerator and fixes the output digit. -/
theorem encode (h₅ : Header.Full 91 5 14) (h₆ : Header.Full 60 6 14)
    {z : ℕ} (hz : ¬3 ∣ z) (y : ℕ) {m j : ℕ} {v : ℤ} (hj : j ≤ 8)
    (h : Marks coeff m j v) :
    ∃ t H : ℤ, Small m z y t H ∧ H ≡ v [ZMOD (2 : ℤ) ^ m] := by
  obtain ⟨w, hw, ho, he⟩ := low_word (by omega) h
  let k := 13 - j
  have hk : 5 ≤ k := by unfold k; omega
  have hk' : k ≤ 13 := Nat.sub_le _ _
  let a := 3 ^ k * numerator w + 3 ^ 13 * y
  have ha : 3 ∣ a := dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    (dvd_mul_of_dvd_left (by decide) _)
  obtain ⟨x, hx, hm⟩ := shifted_residue hz ha (m + 91) m
  obtain ⟨u, hu, hu', hc, hmax⟩ := header h₅ h₆ hk hk' hx
  have hlen : (u ++ w).length = m + 91 := by rw [List.length_append, hu, hw, add_comm]
  have hones : ones (u ++ w) = 13 := by
    rw [show ones (u ++ w) = ones u + ones w by simp [ones], hu', ho]
    exact Nat.sub_add_cancel (by omega)
  have hd : numerator (u ++ w) + 3 ^ 13 * y ≡ 2 ^ (m + 91) * z [MOD 3 ^ 14] := by
    rw [Joined.append_value, hw, hu', add_assoc]
    exact ((hc.mul_left _).add_right _).trans hm
  have hl : 3 ^ k * numerator w ≤ 3 ^ 14 * 2 ^ m := by
    have h₁ := numerator_bound w
    rw [hw, ho] at h₁
    have h₂ := Nat.le_mul_of_pos_left (numerator w + 2 ^ m) (by positivity : 0 < 2 ^ j)
    calc
      _ ≤ 3 ^ k * (3 ^ j * 2 ^ m) := Nat.mul_le_mul_left _
        ((Nat.le_add_right _ _).trans (h₂.trans h₁))
      _ ≤ _ := by
        rw [← mul_assoc, ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  have hbound : numerator (u ++ w) ≤ 3 ^ 14 * 2 ^ (m + 72) := by
    rw [Joined.append_value, hw, hu', pow_add]
    exact bound_aux hmax hl
  obtain ⟨t, hs⟩ := make_small hlen hones hd hbound
  refine ⟨t, numerator (u ++ w), hs, ?_⟩
  rw [Joined.append_value, hw, hu']
  push_cast
  change (2 : ℤ) ^ m * numerator u + 3 ^ (13 - j) * numerator w ≡ v [ZMOD (2 : ℤ) ^ m]
  rw [he]
  exact Int.modEq_iff_dvd.mpr ⟨-(numerator u : ℤ), by ring⟩

theorem Small.word {m z y : ℕ} {t H : ℤ} (h : Small m z y t H) :
    ∃ w : BWord, w.length = m + 91 ∧ ones w = 13 ∧ (numerator w : ℤ) = H := by
  obtain ⟨⟨w, hw, ho, he⟩, _, _, hh⟩ := h
  exact ⟨w, hw, ho, add_right_cancel (add_right_cancel (he.trans hh.symm))⟩

end CollatzLocal.Narrow.Block
end
