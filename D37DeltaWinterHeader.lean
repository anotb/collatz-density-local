module

public import Level.Five.GateNarrowCompactProof

/-! Seventeen trits for seven marks.  Each bitset fixes the three lowest
trits and rotates only the remaining fourteen.  Only the class 1 modulo
nine is needed at width 71 because five further shifts are available. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Winter.Header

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
  if i = 0 then f 0 else if i = 1 then f 1 else if i = 2 then f 2
  else if i = 4 then f 4 else if i = 5 then f 5 else if i = 7 then f 7
  else if i = 8 then f 8 else 0

private theorem picked {f : ℕ → ℕ} {i j : ℕ} (h : (pick f i).testBit j = true) :
    (f i).testBit j = true := by
  unfold pick at h
  split_ifs at h <;> first | subst i; exact h | simp at h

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

def saturated (t : ℕ) : Prop := bucket 71 3 t = (1 <<< Q) - 1

private theorem one : saturated 1 := by unfold saturated; decide +kernel
private theorem ten : saturated 10 := by unfold saturated; decide +kernel
private theorem nineteen : saturated 19 := by unfold saturated; decide +kernel

theorem initial {x : ℕ} (hx : x < 3^17) (hu : x%9 = 1) : Realizes 71 7 17 x := by
  have hs : saturated (x%27) := by
    rcases (show x%27 = 1 ∨ x%27 = 10 ∨ x%27 = 19 by omega) with h|h|h
    · rw [h]; exact one
    · rw [h]; exact ten
    · rw [h]; exact nineteen
  have hj : x/27 < Q := by unfold Q;omega
  have hb : (bucket 71 3 (x%27)).testBit (x/27) = true := by
    unfold saturated at hs
    rw [hs,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  have hw := sound hb
  rw [show 3^3 = 27 by decide, Nat.mod_add_div] at hw
  exact hw

theorem full : Full 76 7 17 := by
  intro x hx
  obtain ⟨i,hi,hx'⟩ := cycle 1 0 hx
  rw [pow_zero, one_mul] at hx'
  obtain ⟨l,_,he⟩ := cycle 16 i hx
  let y := 2^l % 3^17
  have hy : y < 3^17 := Nat.mod_lt _ (by positivity)
  have hp : 2^i*y ≡ x [MOD 3^17] := ((Nat.mod_modEq _ _).mul_left _).trans he
  have hp' : 2^i*y ≡ 2^i*1 [MOD 3^2] := by
    rw [mul_one]
    exact (hp.of_dvd (pow_dvd_pow _ (by decide : 2 ≤ 17))).trans hx'.symm
  have h₁ : y ≡ 1 [MOD 3^2] := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow_left 2).pow_right i) hp'
  have hs := ((initial hy h₁).shift i).pad (show 71 + i ≤ 76 by omega)
  exact hs.congr (by rw [Nat.mul_comm]; exact hp)

#print axioms sound
#print axioms full

end CollatzLocal.Narrow.DensityRoute.Port.Winter.Header
end
