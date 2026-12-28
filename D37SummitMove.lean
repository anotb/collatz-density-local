module
public import D37OpenRank
public import D37HeaderSmall

/-! A short all-residue extension with an explicitly positive endpoint. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
open _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private theorem unit_input {i a : ℕ} (hi : i=1 ∨ i=2) : ¬ 3 ∣ i+3*a := by omega

private theorem complete {r l : ℕ} (hr : r ≠ 0) (hle : 3^r ≤ 2^l)
    (write : ∀ z, ¬3 ∣ z → ∃ w : BWord, w.length = l ∧ ones w = r ∧
      numerator w ≡ z [MOD 3^(r+1)] ∧ numerator w ≤ 2^l-3^r) :
    Opening.Every r l := by
  intro i a hi _
  let v := 2^l * (i+3*a)
  let z := v-3^r
  have hp : 0 < i+3*a := by omega
  have hv : 2^l ≤ v := Nat.le_mul_of_pos_right _ hp
  have hv' : 3^r ≤ v := hle.trans hv
  have hz : ¬3 ∣ z := by
    intro h
    have h₁ : 3 ∣ z+3^r := dvd_add h (dvd_pow_self _ hr)
    rw [show z+3^r = v from Nat.sub_add_cancel hv'] at h₁
    exact (Nat.prime_three.dvd_mul.mp h₁).elim
      (fun h₂ => (by decide : ¬ 3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow h₂))
      (unit_input hi)
  obtain ⟨w,hw,ho,he,hm⟩ := write z hz
  have hn : numerator w ≤ z := hm.trans (Nat.sub_le_sub_right hv _)
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' hn).mp he
  refine ⟨w,1,b,hw,ho,Or.inl rfl,?_⟩
  rw [mul_add,mul_one,← mul_assoc,← pow_succ,← hb,add_left_comm,Nat.add_sub_of_le hn,add_comm]
  exact Nat.sub_add_cancel hv'

theorem every : Opening.Every 13 35 := by
  refine complete (by decide) (by decide) ?_
  intro z hz
  obtain ⟨w,hw,ho,he,hm⟩ := Header.small (r:=13) (by decide) (by decide) z hz
  exact ⟨w,hw,ho,he,hm.trans (by decide : Header.capBound 13 ≤ 2^35-3^13)⟩

#print axioms every
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
