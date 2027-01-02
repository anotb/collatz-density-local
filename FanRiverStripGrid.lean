module
public import D37SourceLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.River
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/- At a fixed dyadic address the progression still has the exact full trit sum. -/
private theorem stripGrid {q : ℕ} (hq : Odd q) (e z : ℕ)
    (W : ℕ → ℝ) (hp : ∀ y, W (y+q)=W y) :
    (∑ i ∈ range q, W (z+2^e*i)) = ∑ i ∈ range q, W i := by
  induction e generalizing W z with
  | zero =>
    simpa only [pow_zero,one_mul,add_comm z] using Profile.shift_sum W z q hp
  | succ e ih =>
    have hf (i : ℕ) : W (2*(i+q)+z) = W (2*i+z) := by
      rw [show 2*(i+q)+z=2*i+z+q+q by omega,hp,hp]
    have hg (i : ℕ) : W (i+q+z) = W (i+z) := by
      rw [show i+q+z=i+z+q by omega,hp]
    have hu := (Profile.odd_grid (fun i => W (i+z)) q (Nat.odd_iff.mp hq) hg).1
    have ht := (ih 0 (fun i => W (2*i+z)) hf).trans (hu.trans (Profile.shift_sum W z q hp))
    simpa only [zero_add,pow_succ',mul_assoc,add_comm z] using ht

private theorem stripGrids {q : ℕ} (hq : Odd q) (e z k : ℕ)
    (W : ℕ → ℝ) (hp : ∀ y, W (y+q)=W y) :
    (∑ i ∈ range (k*q), W (z+2^e*i)) = (k:ℝ)*(∑ i ∈ range q, W i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    simp only [mul_add,← add_assoc,stripGrid hq e (z+2^e*(k*q)) W hp]
    push_cast
    ring

private theorem stripFirst (s v d : ℕ) (hd : 0<d) :
    ∃ z, s≤z ∧ z<s+d ∧ z ≡ v [MOD d] := by
  let z := d*(s/d)+v%d
  have hz : z ≡ v [MOD d] :=
    Nat.modulus_mul_add_modEq_iff.mpr (Nat.mod_modEq v d)
  have hu := Nat.mod_add_div s d
  have hx := Nat.mod_lt v hd
  have hy := Nat.mod_lt s hd
  by_cases h : s≤z
  · exact ⟨z,h,by unfold z;omega,hz⟩
  · exact ⟨z+d,by unfold z;omega,by omega,Nat.add_modEq_right.trans hz⟩

def stripClass (s e v k q : ℕ) :=
  (Ico s (s+2^e*(k*q))).filter (fun y => y ≡ v [MOD 2^e])

theorem stripClass_sum {q : ℕ} (hq : Odd q) (s e v k : ℕ)
    (W : ℕ → ℝ) (hp : ∀ y, W (y+q)=W y) :
    (∑ y ∈ stripClass s e v k q, W y) = (k:ℝ)*(∑ i ∈ range q, W i) := by
  obtain ⟨z,hz,hu,he⟩ := stripFirst s v (2^e) (Nat.two_pow_pos _)
  have hs : stripClass s e v k q = (range (k*q)).image (fun i => z+2^e*i) := by
    ext y
    simp only [stripClass,mem_filter,mem_Ico,mem_image,mem_range]
    constructor
    · rintro ⟨⟨hy,hy'⟩,hg⟩
      have hc := hg.trans he.symm
      have hzy : z≤y := by
        by_contra! h
        have ht := hc.add_le_of_lt h
        omega
      obtain ⟨i,hi⟩ := (Nat.modEq_iff_exists_eq_add hzy).mp hc.symm
      refine ⟨i,?_,hi.symm⟩
      by_contra! h
      have ht := Nat.mul_le_mul_left (2^e) h
      omega
    · rintro ⟨i,hi,rfl⟩
      have ht := Nat.mul_le_mul_left (2^e) (show i+1≤k*q from hi)
      rw [Nat.mul_succ] at ht
      exact ⟨⟨by omega,by omega⟩,(Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).trans he⟩
  rw [hs,sum_image]
  · exact stripGrids hq e z k W hp
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h)

#print axioms stripClass_sum

end
end CollatzLocal.Narrow.DensityRoute.Port.River
end
