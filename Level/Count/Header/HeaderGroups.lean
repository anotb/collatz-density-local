module

public import Level.Count.Header.HeaderGroupsBase
public import Level.Count.Lift.LiftLocal
public import Level.Count.Lift.LiftShort
public import Level.Count.Selection.ProfileGeometry
public import Level.Count.Comparison.CompactClose

/-!
# Closing an entire upper group

Each capacity uses just one reference. The labels and allocation of
marks may be chosen after the reference has been fixed. The summation
keeps the same low binary residue and adds the two bounds separately.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open CollatzPosDens.Level.FixedTime CollatzLocal.Fold Gauss

theorem highSlots13 {cost : ℕ → ℕ} {m x y e : ℕ} (hx : ¬3 ∣ x)
    (he : 91 ≤ e ∧ e ≤ 123) (hc : ∀ j, 187 ≤ cost j) :
    HighSlots 13 64 m x y e 4 cost := by
  obtain ⟨z, _, hz⟩ := residue hx (a := 3 ^ 13 * y)
    (dvd_mul_of_dvd_left (by decide) _) 13 (m + 64 + e) (m + 64)
  let A := 2 ^ (m + 64) * (z % 3 ^ 14)
  have ha : A ≤ 2 ^ (m + 64) * 3 ^ 14 :=
    Nat.mul_le_mul_left _ (Nat.mod_lt _ (by positivity)).le
  have hmod := (Nat.mod_modEq z (3 ^ 14)).mul_left (2 ^ (m + 64))
  refine ⟨A, dvd_mul_right _ _, (hmod.add_right _).trans hz, ?_⟩
  intro j w hw hk
  have hj := hc j
  obtain ⟨H, hs, hm, hb⟩ := close13_high (t := m + 64) (b := m)
    (D := m + 64 + e) (L := cost j) hx (by omega) (rfl : ones w = ones w)
    hk (by omega) (by omega) y
  exact ⟨H, hs, hm, ha.trans (Nat.le_add_left _ _), hb.trans (Nat.le_add_left _ _)⟩

private theorem highSlots {p : Profile} (hr : Regular p) (x y e v : ℕ) (hx : ¬3 ∣ x)
    (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    (hv : if p.wide = 0 then v = 4 else v = 7 ∨ v = 6) :
    HighSlots p.steps (highWidth p) (lowWidth p) x y e v p.duration := by
  by_cases h : p.wide = 0
  · rw [if_pos h] at he hv
    rw [hv, show p.steps = 13 by simp [Profile.steps, h],
      show highWidth p = 64 by simp [highWidth, h]]
    apply highSlots13 hx he
    intro j
    unfold Profile.duration
    omega
  · rw [if_neg h] at he hv
    have hw : p.wide = 1 := by have := hr.wide; omega
    rw [he, show p.steps = 26 by simp [Profile.steps, hw],
      show highWidth p = 192 by simp [highWidth, h]]
    apply highSlots26 hx hv
    intro j
    unfold Profile.duration
    omega

theorem highGroups {p : Profile} (hr : Regular p) (x y e v : ℕ) (hx : ¬3 ∣ x)
    (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    (hv : if p.wide = 0 then v = 4 else v = 7 ∨ v = 6) :
    ∃ A : ℕ, 2 ^ p.width ∣ A ∧ A + 3 ^ p.steps * y ≡
      2 ^ (p.width + e) * x [MOD 3 ^ (p.steps + 1)] ∧
      ∀ {n : ℕ} (slots : List ℕ) (f : Fin n → ℕ) (z : ℕ), slots.length = n →
        (∀ i, f i ≤ v) → Block.Payload p.steps (highWidth p) f z → ∃ H : ℕ,
          Readings p.steps x y (p.width + e) p.duration slots H ∧
          H ≡ 2 ^ (lowWidth p) * z [MOD 2 ^ p.width] ∧
          n * A ≤ H + n * (2 ^ p.width * 3 ^ (p.steps + 1)) ∧
          H ≤ n * A + n * (2 ^ p.width * 3 ^ (p.steps + 1) * highBound v) := by
  obtain ⟨A, hd, hm, hh⟩ := highSlots hr x y e v hx he hv
  have heq : lowWidth p + highWidth p = p.width := Nat.sub_add_cancel hr.width.le
  rw [heq] at hd hm hh
  refine ⟨A, hd, hm, ?_⟩
  intro n slots f z len hf hp
  apply hp.close len
  intro j _ i w hw ho
  have hs := hh j w hw (ho.trans_le (hf i))
  rw [ho] at hs
  exact hs

end CollatzLocal.Narrow.LiftReplay
end
