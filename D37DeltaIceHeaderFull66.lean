module

public import Level.Five.GateNarrowCompactProof

/-! Eighteen trits from eight ordered marks. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Ice.Header

open CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold
open _root_.CollatzLocal.Fold.Header (Realizes Full cycle)
open _root_.CollatzLocal.Narrow.Compact (rotate unrestricted Q)
set_option maxRecDepth 16384
set_option maxHeartbeats 25000000

private theorem turn {v x i : ℕ} (h : (rotate v x).testBit i = true) :
    ∃ j, x.testBit j = true ∧ v + j ≡ i [MOD Q] := by
  simp only [rotate, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
    Nat.testBit_shiftLeft, decide_eq_true_eq, Nat.testBit_shiftRight] at h
  rcases h with h | h
  · refine ⟨_, h.1.2, ((Nat.mod_modEq v Q).symm.add_right _).trans ?_⟩
    rw [Nat.add_sub_of_le h.1.1]
  · refine ⟨_, h, ((Nat.mod_modEq v Q).symm.add_right _).trans ?_⟩
    rw [← add_assoc, Nat.add_sub_of_le (Nat.mod_lt v (by decide : 0 < Q)).le,
      Nat.modulus_add_modEq_iff]

private theorem any {d r a i : ℕ} (h : (unrestricted d r a).testBit i = true) :
    ∃ w : BWord, w.length = d ∧ ones w = r ∧ a * numerator w ≡ i [MOD Q] := by
  induction d generalizing r a i with
  | zero =>
    cases r with
    | zero =>
      rw [unrestricted,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨[],rfl,rfl,by rw [numerator,mul_zero,h]⟩
    | succ r => simp [unrestricted] at h
  | succ d ih =>
    cases r with
    | zero =>
      rw [unrestricted,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      obtain ⟨w,hl,ho,he⟩ := Realizes.pad (D:=0) (R:=0) (p:=14) (x:=0)
        ⟨[],rfl,rfl,Nat.ModEq.rfl⟩ (Nat.zero_le (d+1))
      exact ⟨w,hl,ho,by rw [h];simpa only [Q,mul_zero] using he.mul_left a⟩
    | succ r =>
      rw [unrestricted,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨w,hl,ho,he⟩ := ih h
        exact ⟨false::w,by simp [hl],by simpa [ones] using ho,he⟩
      obtain ⟨j,hj,hv⟩ := turn h
      obtain ⟨w,hl,ho,he⟩ := ih hj
      refine ⟨true::w,by simp [hl],by simpa [ones] using ho,?_⟩
      rw [numerator,hl,mul_add,← mul_assoc]
      exact (he.add_left _).trans hv

/-- Normalize the small state passed to recursive calls. -/
def pick (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then f 0 else if i = 1 then f 1 else if i = 2 then f 2 else if i = 4 then f 4 else if i = 5 then f 5 else if i = 7 then f 7 else if i = 8 then f 8 else if i = 10 then f 10 else if i = 11 then f 11 else if i = 13 then f 13 else if i = 14 then f 14 else if i = 16 then f 16 else if i = 17 then f 17 else if i = 19 then f 19 else if i = 20 then f 20 else if i = 22 then f 22 else if i = 23 then f 23 else if i = 25 then f 25 else if i = 26 then f 26 else 0

private theorem picked {f : ℕ → ℕ} {i j : ℕ} (h : (pick f i).testBit j = true) :
    (f i).testBit j = true := by
  by_cases u : i ≤ 26
  · interval_cases i <;> simp [pick] at h <;> exact h
  simp only [pick,ite_false,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega,show i ≠ 7 by omega,show i ≠ 8 by omega,show i ≠ 10 by omega,show i ≠ 11 by omega,show i ≠ 13 by omega,show i ≠ 14 by omega,show i ≠ 16 by omega,show i ≠ 17 by omega,show i ≠ 19 by omega,show i ≠ 20 by omega,show i ≠ 22 by omega,show i ≠ 23 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega] at h
  simp at h

def below (d h t : ℕ) : ℕ :=
  let n := 3^(h+1)
  ((t+n-2^d%n)%n)/3

def bucket : ℕ → ℕ → ℕ → ℕ
  | d, 0, t => if t = 0 then unrestricted d 4 1 else 0
  | 0, _+1, _ => 0
  | d+1, h+1, t =>
    let u := below d h t
    let c := (2^d + 3*u) / 3^(h+1)
    bucket d (h+1) t ||| (if 2^d + 3*u = t + 3^(h+1)*c then
      rotate c (pick (bucket d h) u) else 0)
termination_by structural d _ _ => d

private theorem bottom {d t i : ℕ} (h : (bucket d 0 t).testBit i = true) :
    Realizes d (0+4) (0+14) (t+3^0*i) := by
  rw [bucket] at h
  split at h
  · subst t
    obtain ⟨w,hl,ho,he⟩ := any h
    rw [one_mul] at he
    rw [pow_zero,one_mul,zero_add,zero_add]
    exact ⟨w,hl,ho,by simpa only [Q,zero_add] using he⟩
  simp at h

theorem sound {d h t i : ℕ} (hb : (bucket d h t).testBit i = true) :
    Realizes d (h+4) (h+14) (t+3^h*i) := by
  induction d generalizing h t i with
  | zero =>
    cases h with
    | zero => exact bottom hb
    | succ h => simp [bucket] at hb
  | succ d ih =>
    cases h with
    | zero => exact bottom hb
    | succ h =>
      let u := below d h t
      let c := (2^d + 3*u) / 3^(h+1)
      rw [bucket,Nat.testBit_or,Bool.or_eq_true] at hb
      rcases hb with hb | hb
      · exact (ih hb).pad (Nat.le_succ _)
      by_cases hc : 2^d + 3*u = t + 3^(h+1)*c
      · rw [ite_eq_left hc] at hb
        obtain ⟨j,hj,hv⟩ := turn hb
        obtain ⟨w,hl,ho,he⟩ := ih (picked hj)
        refine ⟨true::w,by simp [hl],by rw [ones,List.count_cons_self,← ones,ho],?_⟩
        rw [numerator,hl]
        have hr := (he.mul_left' 3).add_left (2^d)
        have hv' := (hv.mul_left' (3^(h+1))).add_left t
        rw [← pow_succ' 3 (h+14), show h+14+1 = h+1+14 by omega] at hr
        change 2^d + 3*numerator w ≡ 2^d + 3*(u+3^h*j) [MOD 3^(h+1+14)] at hr
        rw [show 2^d+3*(u+3^h*j) = t+3^(h+1)*(c+j) by
          rw [mul_add,← add_assoc,hc,pow_succ];ring] at hr
        rw [Q,← pow_add] at hv'
        exact hr.trans hv'
      · rw [ite_eq_right hc] at hb
        simp at hb

def saturated (t : ℕ) : Prop := bucket 65 4 t = (1 <<< Q) - 1

theorem checked0 : saturated 1 ∧ saturated 4 ∧ saturated 7 := by
  unfold saturated
  decide +kernel
theorem checked3 : saturated 10 ∧ saturated 13 ∧ saturated 16 := by
  unfold saturated
  decide +kernel
theorem checked6 : saturated 19 ∧ saturated 22 ∧ saturated 25 := by
  unfold saturated
  decide +kernel
theorem checked9 : saturated 28 ∧ saturated 31 ∧ saturated 34 := by
  unfold saturated
  decide +kernel
theorem checked12 : saturated 37 ∧ saturated 40 ∧ saturated 43 := by
  unfold saturated
  decide +kernel
theorem checked15 : saturated 46 ∧ saturated 49 ∧ saturated 52 := by
  unfold saturated
  decide +kernel
theorem checked18 : saturated 55 ∧ saturated 58 ∧ saturated 61 := by
  unfold saturated
  decide +kernel
theorem checked21 : saturated 64 ∧ saturated 67 ∧ saturated 70 := by
  unfold saturated
  decide +kernel
theorem checked24 : saturated 73 ∧ saturated 76 ∧ saturated 79 := by
  unfold saturated
  decide +kernel

theorem initial {x : ℕ} (hx : x < 3^18) (hu : x%3 = 1) : Realizes 65 8 18 x := by
  obtain ⟨block1,block4,block7⟩ := checked0
  obtain ⟨block10,block13,block16⟩ := checked3
  obtain ⟨block19,block22,block25⟩ := checked6
  obtain ⟨block28,block31,block34⟩ := checked9
  obtain ⟨block37,block40,block43⟩ := checked12
  obtain ⟨block46,block49,block52⟩ := checked15
  obtain ⟨block55,block58,block61⟩ := checked18
  obtain ⟨block64,block67,block70⟩ := checked21
  obtain ⟨block73,block76,block79⟩ := checked24
  have hs : saturated (x%81) := by
    rcases (show x%81 = 1 ∨ x%81 = 4 ∨ x%81 = 7 ∨ x%81 = 10 ∨ x%81 = 13 ∨ x%81 = 16 ∨ x%81 = 19 ∨ x%81 = 22 ∨ x%81 = 25 ∨ x%81 = 28 ∨ x%81 = 31 ∨ x%81 = 34 ∨ x%81 = 37 ∨ x%81 = 40 ∨ x%81 = 43 ∨ x%81 = 46 ∨ x%81 = 49 ∨ x%81 = 52 ∨ x%81 = 55 ∨ x%81 = 58 ∨ x%81 = 61 ∨ x%81 = 64 ∨ x%81 = 67 ∨ x%81 = 70 ∨ x%81 = 73 ∨ x%81 = 76 ∨ x%81 = 79 by omega) with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · rw [h]; exact block1
    · rw [h]; exact block4
    · rw [h]; exact block7
    · rw [h]; exact block10
    · rw [h]; exact block13
    · rw [h]; exact block16
    · rw [h]; exact block19
    · rw [h]; exact block22
    · rw [h]; exact block25
    · rw [h]; exact block28
    · rw [h]; exact block31
    · rw [h]; exact block34
    · rw [h]; exact block37
    · rw [h]; exact block40
    · rw [h]; exact block43
    · rw [h]; exact block46
    · rw [h]; exact block49
    · rw [h]; exact block52
    · rw [h]; exact block55
    · rw [h]; exact block58
    · rw [h]; exact block61
    · rw [h]; exact block64
    · rw [h]; exact block67
    · rw [h]; exact block70
    · rw [h]; exact block73
    · rw [h]; exact block76
    · rw [h]; exact block79
  have hj : x/81 < Q := by unfold Q;omega
  have hb : (bucket 65 4 (x%81)).testBit (x/81) = true := by
    unfold saturated at hs
    rw [hs,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  have hw := sound hb
  rw [show 3^4 = 81 by decide, Nat.mod_add_div] at hw
  exact hw

theorem full : Full 66 8 18 := by
  intro x hx
  obtain ⟨i,hi,hx'⟩ := cycle 0 0 hx
  rw [pow_zero, one_mul] at hx'
  obtain ⟨l,_,he⟩ := cycle 17 i hx
  let y := 2^l % 3^18
  have hy : y < 3^18 := Nat.mod_lt _ (by positivity)
  have hp : 2^i*y ≡ x [MOD 3^18] := ((Nat.mod_modEq _ _).mul_left _).trans he
  have hp' : 2^i*y ≡ 2^i*1 [MOD 3^1] := by
    rw [mul_one]
    exact (hp.of_dvd (pow_dvd_pow _ (by decide : 1 ≤ 18))).trans hx'.symm
  have h₁ : y ≡ 1 [MOD 3^1] := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow_left 1).pow_right i) hp'
  have hs := ((initial hy h₁).shift i).pad (show 65 + i ≤ 66 by omega)
  exact hs.congr (by rw [Nat.mul_comm]; exact hp)

#print axioms full
end CollatzLocal.Narrow.DensityRoute.Port.Ice.Header
end
