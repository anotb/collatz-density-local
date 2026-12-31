module
public import D37DeltaShift
public import D37Tally29Core
public import D37HeaderSmall
public import Level.Five.GateNarrowCompactWide

/-! Fixed rank thirteen. The last two budgets allow a short correction
of weight four or three when the original word already uses nine or ten marks. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Tally29

open CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def supported (v : ℕ) : Prop := v = 7 ∨ v = 9 ∨ v = 10

theorem reserve {v : ℕ} (hv : supported v) :
    21 ≤ clearance v ∧ 3^13*2 ≤ 2^(clearance v) ∧ v ≤ 10 := by
  rcases hv with rfl | rfl | rfl <;> decide +kernel

private theorem long_header {v j x : ℕ} (hv : v = 9 ∨ v = 10) (hj : j ≤ v)
    (hx : ¬3 ∣ x) :
    ∃ u : BWord, u.length ≤ clearance v ∧ ones u = 13-j ∧
      numerator u ≡ x [MOD 3^14] ∧
      numerator u + 3^14 < 3^14*2^(clearance v-21) := by
  have hf : 192 ≤ clearance v := by rcases hv with rfl | rfl <;> decide
  by_cases h8 : j ≤ 8
  · obtain ⟨u,hu,ho,hm,_,hb⟩ := Header.low (v:=8) (f:=clearance v) le_rfl h8
      ((by decide : Header.capGuard (13-8) ≤ 192).trans hf) hx
    refine ⟨u,hu.le.trans ((by decide : Header.capWidth (13-8) ≤ 192).trans hf),ho,hm,?_⟩
    exact (Nat.add_le_add_left (by decide : 3^14 ≤ 2*3^14) _).trans_lt hb
  by_cases h9 : j = 9
  · subst j
    obtain ⟨u,hu,ho,hm⟩ := Compact.full185 x hx
    have hb := numerator_bound u
    rw [hu,ho] at hb
    refine ⟨u,hu.le.trans ((by decide : 185 ≤ 192).trans hf),ho,hm,?_⟩
    have h : numerator u + 3^14 < 3^14*2^(192-21) := by omega
    exact h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hv' : v = 10 := by omega
  have hj' : j = 10 := by omega
  subst v
  subst j
  obtain ⟨u,hu,ho,hm⟩ := Compact.full600 x hx
  have hb := numerator_bound u
  rw [hu,ho] at hb
  exact ⟨u,hu.le.trans (by decide),ho,hm,by change numerator u + 3^14 < 3^14*2^(612-21); omega⟩

theorem masks {v D n : ℕ} (hv : supported v) (hD : clearance v + n ≤ D) :
    Opening.Closes 13 D n v (clearance v) := by
  intro z hz w hw hj
  subst n
  rcases hv with rfl | hv
  · have hwidth : Header.capWidth (13-7) + w.length ≤ D :=
      (Nat.add_le_add_right (by decide : Header.capWidth (13-7) ≤ clearance 7) _).trans hD
    obtain ⟨t,hl,ho,ht,hm,hb⟩ := Header.align (v:=7) (f:=clearance 7)
      (by decide) hj (by decide) hz hwidth 1
    rw [mul_one] at ht
    exact ⟨t,hl,ho,ht,hm,(Nat.le_add_right ..).trans_lt hb⟩
  let k := 13-ones w
  have hk : 0 < k := by unfold k; omega
  have hd : 3 ∣ 3^k*numerator w + 3^13 :=
    dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _) (by decide)
  obtain ⟨x,hx,he⟩ := Block.shifted_residue hz hd D w.length
  obtain ⟨u,ul,uo,un,ub⟩ := long_header hv hj hx
  obtain ⟨t,tl,to',tn⟩ := Block.pad_word (u ++ w) D
    (by rw [List.length_append]; exact (Nat.add_le_add_right ul _).trans hD)
  rw [ones_append,uo] at to'
  rw [Joined.append_value,uo] at tn
  have ge : 3^k*numerator w ≤ 2^w.length*3^14 := by
    have h : numerator w ≤ 3^ones w * 2^w.length :=
      (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _
        (show 0 < 2 ^ ones w by positivity)).trans (numerator_bound w))
    refine (Nat.mul_le_mul_left (3^k) h).trans ?_
    rw [← Nat.mul_assoc, ← pow_add, show k+ones w=13 by unfold k;omega, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  refine ⟨t,tl,by omega,?_,?_,?_⟩
  · rw [tn,add_assoc]
    exact ((un.mul_left _).add_right _).trans he
  · rw [tn]
    exact Nat.ModEq.modulus_mul_add
  · rw [tn]
    have ht := Nat.mul_lt_mul_of_pos_left ub (by positivity : 0 < 2^w.length)
    rw [Nat.mul_add] at ht
    exact (Nat.add_le_add_left ge _).trans_lt ht

#print axioms reserve
#print axioms masks
end CollatzLocal.Narrow.DensityRoute.Port.Tally29
end
