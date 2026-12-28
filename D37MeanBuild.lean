module
public import D37MeanTapes
public import D37SeedMask

/-! A positive remainder admits the prescribed extra mark exactly when the
cleared lowest position is still available. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Intake
open Finset Peel FourRoute _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def Has (t k x : ℕ) : Prop :=
  ∃ v : BWord, v.length = t ∧ ones v = k ∧ classNum v = x

theorem power_odd (k : ℕ) : 3^k%2 = 1 := by rw [Nat.pow_mod]; simp

theorem last_bit (v : BWord) (b : Bool) :
    classNum (v++[b])%2 = if b then 1 else 0 := by
  cases b <;> simp [classNum_snoc,Nat.add_mod,power_odd]

theorem add_mark {x r k : ℕ} (v : BWord) (hc : ones v = k)
    (hx : 0 < x) (ht : x < 2^v.length) (hr : x < 2^r)
    (he : x = classNum v+3^k*trailing r x) : Has v.length (k+1) x := by
  induction v using List.reverseRecOn generalizing x r with
  | nil => simp only [List.length_nil,pow_zero] at ht; omega
  | append_singleton v b ih =>
    cases r with
    | zero => rw [pow_zero] at hr; omega
    | succ r =>
      have hb : b=false := by
        by_contra! hn
        have ho : classNum (v++[b])%2=1 := by rw [last_bit]; simp [hn]
        rcases Nat.mod_two_eq_zero_or_one x with h|h
        · obtain ⟨m,hm⟩ : ∃ m, x=m*2 := ⟨x/2,by omega⟩
          rw [hm,even_tag,← mul_assoc] at he
          omega
        rw [odd_tag h hr,mul_one] at he
        have := power_odd k
        omega
      subst b
      have hv : ones v=k := by simpa [ones] using hc
      simp only [List.length_append,List.length_singleton,pow_succ] at ht
      rw [pow_succ] at hr
      rw [classNum_snoc,ite_eq_right (by decide : ¬ false=true),add_zero] at he
      rcases Nat.mod_two_eq_zero_or_one x with h|h
      · obtain ⟨m,rfl⟩ : ∃ m, x=m*2 := ⟨x/2,by omega⟩
        rw [even_tag,← mul_assoc,← add_mul] at he
        obtain ⟨w,hw,hwc,hwe⟩ := ih hv (by omega : 0<m) (by omega) (by omega)
          (Nat.eq_of_mul_eq_mul_right (by decide : 0<2) he)
        exact ⟨w++[false], by simp [hw], by simpa [ones] using hwc,
          by rw [classNum_snoc,hwe]; simp⟩
      rw [odd_tag h (by rw [pow_succ]; exact hr),mul_one] at he
      unfold ones at hv
      refine ⟨v++[true],by simp,by simp [ones,hv],?_⟩
      rw [classNum_snoc,ite_eq_left rfl,hv,← he]

theorem last_true {v : BWord} (h : classNum v % 2 = 1) :
    v.getLast? = some true := by
  obtain rfl|⟨w,b,rfl⟩ := List.eq_nil_or_concat' v
  · simp [classNum] at h
  cases b
  · rw [last_bit] at h; contradiction
  simp

theorem residue {v : BWord} (h : classNum v % K = (231286882018804460 * 2^v.length) % K) :
    headResidue 37 v = ↑address := by
  have hw : (classNum v:ResidueGroup 37) = ↑(address*2^v.length:ℕ) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have e : boff v * 2^v.length = ((classNum v:ℤ):ℚ) := by
    rw [Int.cast_natCast,classNum_eq]
  rw [headResidue,dyadicRed_boff 37 v e,Int.cast_natCast,hw,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_assoc,two_pow_mul_inv_two_pow,mul_one]

#print axioms add_mark
#print axioms last_true
#print axioms residue
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Intake
end
