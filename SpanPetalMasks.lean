module

public import SpanPetalForm
public import D37DeltaBloomMasks

/-!
# Extra mobile marks inside a fixed clearance

The input label selects the original rank and clearance. A separate
function records how many mobile marks can now be closed there.
-/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanPetal

open BloomMasks (rank supported clearance reserve)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def Masks (M : ℕ → ℕ) : Prop :=
  ∀ v, supported v →
    M v ≤ 13*rank v ∧
    (∀ {D n : ℕ}, clearance v+n ≤ D → Opening.Closes (13*rank v) D n (M v) (clearance v))

theorem masksOriginal : Masks id := fun _ hv =>
  ⟨(reserve hv).2.2.1, fun hD => BloomMasks.masks hv hD⟩

theorem update {M N : ℕ → ℕ} (old : Masks M)
    (updates : ∀ v, supported v → N v ≠ M v →
      N v ≤ 13*rank v ∧
      (∀ {D n : ℕ}, clearance v+n ≤ D → Opening.Closes (13*rank v) D n (N v) (clearance v))) :
    Masks N := by
  intro v hv
  by_cases h : N v = M v
  · rw [h]
    exact old v hv
  exact updates v hv h

theorem relax {r f g v : ℕ} (h : f ≤ g)
    (c : ∀ {D n : ℕ}, f+n ≤ D → Opening.Closes r D n v f) :
    ∀ {D n : ℕ}, g+n ≤ D → Opening.Closes r D n v g := by
  intro D n hg x hx w hw ho
  obtain ⟨t,hl,hm,hn,hv,hb⟩ := c (D:=D) (n:=n) (by omega) x hx w hw ho
  exact ⟨t,hl,hm,hn,hv,hb.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_right h 21))))⟩

theorem masksCap (h13 : ∀ {D n : ℕ}, 275+n ≤ D → Opening.Closes 26 D n 15 275)
    (h15 : ∀ {D n : ℕ}, 390+n ≤ D → Opening.Closes 26 D n 16 390) : Masks Cap := by
  apply update masksOriginal
  intro v _ he
  have hh : v = 13 ∨ v = 14 ∨ v = 15 := by
    unfold Cap id at he
    split_ifs at he <;> omega
  rcases hh with rfl|rfl|rfl
  · exact ⟨by decide, h13⟩
  · exact ⟨by decide, relax (by decide : 275 ≤ 322) h13⟩
  · exact ⟨by decide, h15⟩

theorem masksCap16 (h13 : ∀ {D n : ℕ}, 275+n ≤ D → Opening.Closes 26 D n 15 275)
    (h14 : ∀ {D n : ℕ}, 322+n ≤ D → Opening.Closes 26 D n 16 322) : Masks Cap16 := by
  apply update (masksCap h13 (relax (by decide : 322 ≤ 390) h14))
  intro v _ he
  have hh : v = 14 := by
    unfold Cap16 Cap at he
    split_ifs at he <;> omega
  subst v
  exact ⟨by decide, h14⟩

#print axioms update
#print axioms masksCap
#print axioms masksCap16
end CollatzLocal.Narrow.DensityRoute.Port.SpanPetal
end
