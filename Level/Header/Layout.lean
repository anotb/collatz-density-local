module

public import Level.Header.Base

/-!
# Seven positions below the header

A mark at position k in a row has coefficient 3^(9−k).
Unused positions lie just beyond the low binary interval.
-/

@[expose] public section
namespace FourRoute.Wide

open Finset
open Route.Moment (Marks)

def coeff (i : ℕ) : ℤ := 3 ^ (9 - i % 7)

def tail (a b c d e f g : ℕ) : ℤ :=
  2 ^ g + 3 * (2 ^ f + 3 * (2 ^ e + 3 * (2 ^ d +
    3 * (2 ^ c + 3 * (2 ^ b + 3 * 2 ^ a)))))

theorem tail_ok {a b c d e f g B : ℕ}
    (ha : a < b) (hb : b < c) (hc : c < d) (hd : d < e) (he : e < f) (hf : f < g)
    (hg : g < B) : Row 7 B (tail a b c d e f g) :=
  .cons hg (.cons hf (.cons he (.cons hd (.cons hc (.cons hb (.cons ha (.nil _)))))))

private def slot (m j : ℕ) (f : ℕ → ℕ) (i k : ℕ) : ℕ :=
  if i * 7 + k < j then f (i * 7 + k) else m + k

private def entry (j : ℕ) (f : ℕ → ℕ) (u : ℕ) : ℤ :=
  if u < j then coeff u * 2 ^ f u else 0

private theorem slot_le {m j : ℕ} {f : ℕ → ℕ} (hf : ∀ u < j, f u < m)
    (i k : ℕ) : slot m j f i k ≤ m + k := by
  unfold slot
  split
  · next h => exact (hf _ h).le.trans (Nat.le_add_right _ _)
  · exact le_rfl

private theorem slot_inc {m j : ℕ} {f : ℕ → ℕ} (hf : ∀ u < j, f u < m)
    (hs : ∀ u v : ℕ, u < v → v < j → f u < f v) (i k : ℕ) :
    slot m j f i k < slot m j f i (k + 1) := by
  by_cases h : i * 7 + (k + 1) < j
  · unfold slot
    rw [ite_eq_left (by omega : i * 7 + k < j), ite_eq_left h]
    exact hs _ _ (by omega) h
  · refine (slot_le hf i k).trans_lt ?_
    unfold slot
    rw [ite_eq_right h]
    omega

private theorem slot_value (m j : ℕ) (f : ℕ → ℕ) (i k : ℕ) (hk : k < 7) :
    (3 : ℤ) ^ (9 - k) * 2 ^ slot m j f i k ≡
      entry j f (i * 7 + k) [ZMOD (2 : ℤ) ^ m] := by
  unfold slot entry
  by_cases h : i * 7 + k < j
  · rw [ite_eq_left h, ite_eq_left h, coeff, show (i * 7 + k) % 7 = k by omega]
  · rw [ite_eq_right h, ite_eq_right h, Int.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

private def lower (w j : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℤ :=
  tail (slot w j f i 0) (slot w j f i 1) (slot w j f i 2)
    (slot w j f i 3) (slot w j f i 4) (slot w j f i 5) (slot w j f i 6)

private theorem low_value (w j : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    3 ^ 3 * lower w j f i ≡ ∑ k ∈ range 7, entry j f (i * 7 + k) [ZMOD (2 : ℤ) ^ w] := by
  have he : 3 ^ 3 * lower w j f i =
      ∑ k ∈ range 7, (3 : ℤ) ^ (9-k) * 2 ^ slot w j f i k := by
    unfold lower tail
    norm_num [sum_range_succ]
    ring
  rw [he, Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun k hk => (slot_value w j f i k (mem_range.mp hk)).dvd

private theorem row_short {w m D j : ℕ} {z : ℤ} (H : Book) (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hD : m ≤ D) (hm : w + 210 = m) {f : ℕ → ℕ} (hf : ∀ u < j, f u < w)
    (hs : ∀ u v : ℕ, u < v → v < j → f u < f v) (i : ℕ) :
    ∃ t : ℤ, Small m D z y t ∧
      cost D z y t ≡ ∑ k ∈ range 7, entry j f (i * 7 + k) [ZMOD (2 : ℤ) ^ w] := by
  have htail : Row 7 (w+7) (lower w j f i) := by
    have hs' := slot_inc hf hs i
    exact tail_ok (hs' 0) (hs' 1) (hs' 2) (hs' 3) (hs' 4) (hs' 5)
      (Nat.lt_succ_of_le (slot_le hf i 6))
  obtain ⟨a, t, ha, h⟩ := complete (D := D) H.low (by decide) (by omega : 1 ≤ w+7)
    hz y (lower w j f i)
  have hcost : Row 10 m (cost D z y t) := by
    rw [h]
    exact (ha.join htail).raise (by omega)
  refine ⟨t, ⟨hcost.raise hD, hcost.bounds.1, ?_⟩, ?_⟩
  · rw [Q, pow_add]
    linarith only [hcost.bounds.2, (by positivity : (0 : ℤ) ≤ 2 ^ m)]
  · have hh : a * (2 : ℤ) ^ (w+7) ≡ 0 [ZMOD (2 : ℤ) ^ w] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    rw [h]
    simpa only [zero_add] using hh.add (low_value w j f i)

private theorem sum_rows (g : ℕ → ℤ) (L : ℕ) :
    (∑ i ∈ range L, ∑ k ∈ range 7, g (i * 7 + k)) =
      ∑ u ∈ range (L * 7), g u := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private theorem sum_entries {j L : ℕ} (hj : j ≤ 7 * L) (f : ℕ → ℕ) :
    (∑ i ∈ range L, ∑ k ∈ range 7, entry j f (i * 7 + k)) =
      ∑ u ∈ range j, coeff u * 2 ^ f u := by
  rw [sum_rows]
  calc
    _ = ∑ u ∈ range j, entry j f u := by
      symm
      refine sum_subset (range_mono (by omega : j ≤ L * 7)) ?_
      intro u _ hu
      exact ite_eq_right (fun h : u < j => hu (mem_range.mpr h))
    _ = _ := sum_congr rfl fun u hu => ite_eq_left (mem_range.mp hu)

theorem layout {m w j D L : ℕ} {z v : ℤ} (H : Book) (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ)
    (hD : m ≤ D) (hm : w + 210 = m) (hj : j ≤ 7 * L) (hw : Marks coeff w j v) :
    ∃ a : ℕ → ℤ, (∀ i < L, Small m D z y (a i)) ∧
      (∑ i ∈ range L, cost D z y (a i)) ≡ v [ZMOD (2 : ℤ) ^ w] := by
  obtain ⟨f, hf, hs, rfl⟩ := hw
  choose a ha using row_short H hz y hD hm hf hs
  refine ⟨a, fun i _ => (ha i).1, ?_⟩
  rw [← sum_entries hj f, Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i _ => (ha i).2.dvd

end FourRoute.Wide
end
