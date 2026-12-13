module

public import Level.Descent.Crossings.Zone

/-! Charging starts to the weighted observations at a prescribed odd count. -/

@[expose] public section
namespace CollatzLocal.Line
open CollatzLocal.Descent hiding weight span
open Finset CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

variable {k u b X Y : ℕ} {U S : Finset ℕ}

theorem foot_le_of_gap (big : 2 ^ 40 ≤ k) (gap : 2 ^ (136 * k) * Y ≤ X)
    (hh : X < 3 * threshold k u) : Y ≤ foot k u := by
  have h0 : 9 * 2 ^ (132 * k) ≤ (2: ℕ) ^ (136 * k) := by
    have hi : 4 + 132 * k ≤ 136 * k := by omega
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hi)
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (by decide)
  have h1 : 3 * threshold k u = 9 * 2 ^ (132 * k) * foot k u := by
    unfold threshold gate
    rw [show 132 * k = 4 * k + 128 * k by omega, pow_add]
    ring
  rw [h1] at hh
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right Y h0).trans (gap.trans hh.le))
    (by positivity)

theorem loaded (big : 2 ^ 40 ≤ k) (base : 2 ^ (4 * k ^ 2) ≤ Y) (he : U.card * k ^ 16 ≤ Y)
    (gap : 2 ^ (136 * k) * Y ≤ X) (hl : threshold k u ≤ X) (hh : X < 3 * threshold k u)
    (hS : ∀ x ∈ S, x ∈ Ico X (2 * X) ∧ Miss Y U x ∧ k ≤ oddCount x (4 * k)) :
    harm S ≤ 2 ^ 34 / (k : ℝ) := by
  classical
  have hy := foot_le_of_gap big gap hh
  refine le_trans (sources_weight (D := 4 * k + 1) (V := (zone k u).filter (Miss Y U)) (k := k)
    (B := 1) ?_) ?_
  · intro x hx
    obtain ⟨hi, hf, ho⟩ := hS x hx
    obtain ⟨l, r⟩ := mem_Ico.mp hi
    obtain ⟨t, ht, hc⟩ := count_date ho
    obtain ⟨h1, h2, h3⟩ := to_zone hl hh l r ht
    have stay : Stays Y t x := by
      intro i hi
      have hz := (to_zone hl hh l r (hi.trans ht)).2.2
      exact hy.trans ((gate_ge k u).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans
        (mem_Ico.mp hz).1))
    exact ⟨t, by omega, h1, hc, h2, mem_filter.mpr ⟨h3, hf.later stay⟩, full h2 k⟩
  · exact (mul_le_mul_of_nonneg_left (zone_miss big base hy he)
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

theorem landing_cost (big : 2 ^ 40 ≤ k) (base : 2 ^ (4 * k ^ 2) ≤ Y)
    (he' : U.card * k ^ 16 ≤ Y) (gap : 2 ^ (136 * k) * Y ≤ 2 ^ b)
    (h : ∀ x ∈ S, x ∈ octave b ∧ Miss Y U x) : harm S ≤ 2 ^ 35 / (k : ℝ) := by
  classical
  have hp : 0 < k := by omega
  have hv : threshold k 0 ≤ 2 ^ b := by
    have hh : 3 * threshold k 0 ≤ 2 ^ (4 * k ^ 2) := gate_small big
    exact le_trans (by omega : threshold k 0 ≤ Y)
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ (136 * k))).trans gap)
  obtain ⟨u, hl, hu⟩ := threshold_adapt hv
  let good := fun x => k ≤ oddCount x (4 * k)
  let A := S.filter fun x => ¬good x
  have he := loaded big base he' gap hl hu (S := S.filter good) (by
    intro x hx
    obtain ⟨hx, hg⟩ := mem_filter.mp hx
    obtain ⟨ha, hb⟩ := h x hx
    rw [octave, pow_succ'] at ha
    exact ⟨ha, hb, hg⟩)
  have ho (x : ℕ) (hx : x ∈ A) : 2 ^ b ≤ x ∧ x < 2 ^ (b + 1) :=
    mem_Ico.mp (h _ (mem_filter.mp hx).1).1
  have hb : 4 * k ≤ b + 1 := by
    have hh : 2 ^ (4 * k) ≤ threshold k 0 :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (gate_pos ..))
    exact Nat.le_succ_of_le
      ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hh.trans hv))
  have hc := few_odds big hb (S := A) (fun x hx => mem_range.mpr (ho x hx).2)
    (fun _ hx => lt_of_not_ge (mem_filter.mp hx).2)
  have hs : harm A ≤ 2 / (k : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ A, 1 / (2 : ℝ) ^ b := by
        refine sum_le_sum fun x hx => one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (ho x hx).1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (k : ℝ) ≤ (k : ℝ) ^ 16 :=
          le_self_pow₀ (by exact_mod_cast hp) (by decide)
        exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg A.card)).trans
          (hc.trans_eq (pow_succ' ..))
  rw [harm_parts S good]
  refine (add_le_add he hs).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem landing_count (big : 2 ^ 40 ≤ k) (base : 2 ^ (4 * k ^ 2) ≤ Y)
    (he : U.card * k ^ 16 ≤ Y) (gap : 2 ^ (136 * k) * Y ≤ 2 ^ b)
    (h : ∀ x ∈ S, x ∈ octave b ∧ Miss Y U x) : k * S.card ≤ 2 ^ 36 * 2 ^ b := by
  have hp : 0 < k := by omega
  have hc : (S.card : ℝ) / (2 : ℝ) ^ (b + 1) ≤ harm S := by
    rw [← mul_one_div, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => one_div_le_one_div_of_le ?_ ?_
    · exact_mod_cast lt_of_lt_of_le (by positivity) (mem_Ico.mp (h x hx).1).1
    · exact_mod_cast (mem_Ico.mp (h x hx).1).2.le
  have hv := hc.trans (landing_cost big base he gap h)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ _ b] at hv
  exact_mod_cast (show (k : ℝ) * S.card ≤ (2 : ℝ) ^ 36 * 2 ^ b by linarith only [hv])

end CollatzLocal.Line
end
