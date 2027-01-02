module
public import FanLabels
import Mathlib.Data.Nat.ModEq

/-!
# Terminal residues with unrestricted turns

Every terminal address equals three to the rank times the last value,
reduced modulo the input modulus. For a prescribed residue of that last
value, it suffices to keep the next l-(k+m) ternary digits of the quotient.
Truncated subtraction also handles k+m ≥ l.
-/

@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan
open Finset

private theorem turn_spec (l t : ℕ) (a : Item) :
    num a.2 ≤ code l t a.1 + turns l t a * 3^l ∧ spot l t a < 3^l := by
  let n := num a.2 + (3^l-1) - code l t a.1
  have hp : 0 < 3^l := Nat.pow_pos (by decide)
  have hc : code l t a.1 < 3^l := Nat.mod_lt _ hp
  have hr : n % 3^l < 3^l := Nat.mod_lt _ hp
  have he : n % 3^l + turns l t a * 3^l = n := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div _ _
  unfold spot
  omega

theorem spot_eq {l t : ℕ} {a : Item} (h : sound t a) :
    code l t a.1 + turns l t a * 3^l = spot l t a + num a.2 := by
  have _ := h
  exact (Nat.sub_add_cancel (turn_spec l t a).1).symm

theorem turn_bound (l t : ℕ) (a : Item) : turns l t a * 3^l ≤ num a.2 + 3^l := by
  have h := (turn_spec l t a).2
  unfold spot at h
  omega

private theorem spot_mod {l t k : ℕ} {a : Item} (h : sound t a) (hr : rank a.2 = k) :
    spot l t a = 3^k * walk a.1 a.2 % 3^l := by
  have hc : spot l t a + num a.2 ≡ 3^k * walk a.1 a.2 + num a.2 [MOD 3^l] := by
    rw [← spot_eq h, ← hr, affine h.1, h.2]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_right]
    exact Nat.mod_mod _ _
  exact (Nat.mod_eq_of_lt (turn_spec l t a).2).symm.trans (Nat.ModEq.add_right_cancel' _ hc)

private theorem fill {l t k m : ℕ} (B : Finset ℕ) (S : Finset Item)
    (h : ∀ a ∈ S, sound t a ∧ rank a.2 = k ∧ walk a.1 a.2 % 3^m ∈ B) :
    (S.image (spot l t)).card * 3^k * 3^m ≤ B.card * 3^l * 3^(k+m-l) := by
  let q := 3^(l-(k+m))
  let pack (p : ℕ × ℕ) := 3^k * (p.1 + 3^m * p.2) % 3^l
  have hd : 3^l ∣ 3^k * (3^m*q) := by
    unfold q
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  have hsub : S.image (spot l t) ⊆ (B ×ˢ range q).image pack := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,hr,hb⟩ := h a ha
    let y := walk a.1 a.2
    have hp : 0 < q := Nat.pow_pos (by decide)
    refine mem_image.mpr ⟨(y%3^m, y/3^m%q), mk_mem_product hb
      (mem_range.mpr (Nat.mod_lt _ hp)), ?_⟩
    rw [spot_mod hs hr]
    have hc := (((Nat.mod_modEq (y/3^m) q).mul_left' (3^m)).add_left (y%3^m)).mul_left' (3^k)
    rw [Nat.mod_add_div] at hc
    exact hc.of_dvd hd
  calc
    _ ≤ (B ×ˢ range q).card * 3^k * 3^m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_image_le))
    _ = _ := by
      rw [card_product, card_range]
      unfold q
      simp only [Nat.mul_assoc, ← Nat.pow_add]
      rw [show l-(k+m)+k+m = l + (k+m-l) by omega]

theorem count {l t m k : ℕ} (B : Finset ℕ) (S : Finset Item)
    (h : ∀ a ∈ S, sound t a ∧ rank a.2 = k) :
    ((S.image (spot l t)).card * 3^k ≤ 3^l * 3^(k+m-l)) ∧
    (((S.filter fun a => walk a.1 a.2 % 3^m ∈ B).image (spot l t)).card * 3^k * 3^m ≤
      B.card * 3^l * 3^(k+m-l)) := by
  constructor
  · have hu := fill (l:=l) (t:=t) (k:=k) (m:=0) {0} S
      (fun a ha => ⟨(h a ha).1, (h a ha).2, by simp [Nat.mod_one]⟩)
    simp only [Nat.pow_zero, Nat.mul_one, card_singleton, Nat.one_mul, Nat.add_zero] at hu
    exact hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · refine fill B _ ?_
    intro a ha
    obtain ⟨has,hb⟩ := mem_filter.mp ha
    exact ⟨(h a has).1,(h a has).2,hb⟩

#print axioms spot_eq
#print axioms turn_bound
#print axioms count
end CollatzLocal.TritCube.Path.Fan
end
