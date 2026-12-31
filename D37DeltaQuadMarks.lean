module
public import D37DeltaWinterHeader

/-! Two shorter initial lists use the same fourteen-trit rotations. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.BloomMasks
open CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold
open _root_.CollatzLocal.Fold.Header (Realizes Full cycle)
open _root_.CollatzLocal.Narrow.Compact (Q)
open Winter.Header (bucket sound)
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem a : bucket 117 1 1 = (1 <<< Q)-1 := by decide +kernel
private theorem b : bucket 95 2 1 = (1 <<< Q)-1 := by decide +kernel

theorem full5 : Full 118 5 15 := by
  intro x hx
  obtain ⟨i,hi,hx'⟩ := cycle 0 0 hx
  rw [pow_zero,one_mul] at hx'
  obtain ⟨l,_,he⟩ := cycle 14 i hx
  let y := 2^l % 3^15
  have hy : y < 3^15 := Nat.mod_lt _ (by positivity)
  have hp : 2^i*y ≡ x [MOD 3^15] := ((Nat.mod_modEq _ _).mul_left _).trans he
  have hp' : 2^i*y ≡ 2^i*1 [MOD 3^1] := by
    rw [mul_one]
    exact (hp.of_dvd (pow_dvd_pow _ (by decide : 1 ≤ 15))).trans hx'.symm
  have h₁ : y ≡ 1 [MOD 3^1] := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow_left 1).pow_right i) hp'
  have ht : y%3=1 := h₁
  have hb : (bucket 117 1 (y%3)).testBit (y/3) = true := by
    rw [ht,a,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (show y/3 < Q by unfold Q;omega)
  have hw := sound hb
  rw [show 3^1=3 by decide,Nat.mod_add_div] at hw
  exact ((hw.shift i).pad (show 117+i ≤ 118 by omega)).congr (by rw [mul_comm];exact hp)

theorem full6 : Full 100 6 16 := by
  intro x hx
  obtain ⟨i,hi,hx'⟩ := cycle 1 0 hx
  rw [pow_zero,one_mul] at hx'
  obtain ⟨l,_,he⟩ := cycle 15 i hx
  let y := 2^l % 3^16
  have hy : y < 3^16 := Nat.mod_lt _ (by positivity)
  have hp : 2^i*y ≡ x [MOD 3^16] := ((Nat.mod_modEq _ _).mul_left _).trans he
  have hp' : 2^i*y ≡ 2^i*1 [MOD 3^2] := by
    rw [mul_one]
    exact (hp.of_dvd (pow_dvd_pow _ (by decide : 2 ≤ 16))).trans hx'.symm
  have h₁ : y ≡ 1 [MOD 3^2] := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow_left 2).pow_right i) hp'
  have ht : y%9=1 := h₁
  have hb : (bucket 95 2 (y%9)).testBit (y/9) = true := by
    rw [ht,b,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (show y/9 < Q by unfold Q;omega)
  have hw := sound hb
  rw [show 3^2=9 by decide,Nat.mod_add_div] at hw
  exact ((hw.shift i).pad (show 95+i ≤ 100 by omega)).congr (by rw [mul_comm];exact hp)

#print axioms full5
#print axioms full6
end CollatzLocal.Narrow.DensityRoute.Port.BloomMasks
end
