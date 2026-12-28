module
public import Level.Five.GateNarrowCompactClose
public import Level.Five.GateNarrowLiftShort
public import Level.Five.GateNarrowProfileCyclic
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Opening
open Finset _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime LiftReplay

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def CanClose (x y m e t cap B : ℕ) (cost : ℕ → ℕ) : Prop :=
  ∀ j b : ℕ, m+e ≤ cost j + b →
  ∀ w : BWord, w.length+b=t → ones w ≤ cap →
    ∃ H, Slot 13 x y (m+e) (cost j) H ∧
      H ≡ 2^b*(3^(13-ones w)*numerator w) [MOD 2^t] ∧
      H ≤ (2^m*3^14)*B

variable {x y m e t cap B : ℕ} {cost : ℕ → ℕ}

theorem CanClose.payload {s : List ℕ} {k d b z : ℕ} {f : Fin k → ℕ}
    (hc : CanClose x y m e t cap B cost)
    (hl : s.length=k) (hd : d+b=t)
    (hbudget : ∀ j ∈ s, m+e ≤ cost j + b)
    (hcap : ∀ i, f i ≤ cap) (hp : Block.Payload 13 d f z) :
    ∃ H, Readings 13 x y (m+e) cost s H ∧
      H ≡ 2^b*z [MOD 2^t] ∧ H ≤ k*((2^m*3^14)*B) := by
  obtain ⟨H,hr,hm,_,hu⟩ := hp.close (x:=x) (y:=y) (D:=m+e) (b:=b)
    (t:=t) (cost:=cost) (A:=0) (B:=0) (C:=2^m*3^14*B) hl (by
      intro j hj i w hw ho
      obtain ⟨H,hr,hm,hu⟩ := hc j b (hbudget j hj) w (by omega) (by rw [ho]; exact hcap i)
      rw [ho] at hm
      exact ⟨H,hr,hm,Nat.zero_le _,by simpa only [zero_add] using hu⟩)
  exact ⟨H,hr,hm,by simpa only [mul_zero,zero_add] using hu⟩

theorem close8 (hx : ¬3 ∣ x) (hm : 64 ≤ m) (he : 38 ≤ e) :
    CanClose x y m e (m-64) 8 186 cost := by
  intro j b hl w hw ho
  have h := close13_low hx hw rfl ho (by omega : m-64+91 ≤ m+e) hl y
  rwa [Nat.sub_add_cancel hm] at h

theorem close10 (hx : ¬3 ∣ x) (hm : 584 ≤ m) (he : 38 ≤ e) :
    CanClose x y m e (m-584) 10 186 cost := by
  intro j b hl w hw ho
  have h := close13_early hx hw rfl ho (by omega : m-584+600 ≤ m+e) hl y
  rwa [Nat.sub_add_cancel hm] at h

theorem CanClose.mono {C : ℕ} (hc : CanClose x y m e t cap B cost) (h : B ≤ C) :
    CanClose x y m e t cap C cost := by
  intro j b hl w hw ho
  obtain ⟨H,hr,hm,hu⟩ := hc j b hl w hw ho
  exact ⟨H,hr,hm,hu.trans (Nat.mul_le_mul_left _ h)⟩

#print axioms CanClose.payload
#print axioms close8
#print axioms close10

end CollatzLocal.Narrow.DensityRoute.Port.Opening
end
