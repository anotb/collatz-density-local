module
public import D37CarrySquare
public import Level.Five.GateBatchOrder

/-! Kronecker substitution with a balanced split of the sorted exponents. -/
@[expose] public section
namespace CollatzLocal.CarryCheck
open Batch Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {n A h i : ℕ}

def Series (n A X : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < n, f i = 0 ∨ f i = 2^(32*digit A i)) ∧
    X = ∑ i ∈ range n, f i

theorem digit_zero (A : ℕ) : digit A 0 = A%base := by simp [digit]

theorem digit_low (hi : i < h) : digit (A % bound h) i = digit A i := by
  obtain ⟨j,hj⟩ : ∃ j, h = i+(j+1) := ⟨h-i-1,by omega⟩
  rw [digit,bound_pow,hj,pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd
    _ (dvd_pow_self _ (Nat.succ_ne_zero j))]
  rfl

theorem digit_high (h i : ℕ) : digit (A >>> (64*h)) i = digit A (h+i) := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul,← base_two,Nat.div_div_eq_div_mul,← pow_add]
  rfl

theorem Series.first (hn : 0 < n) : Series n A (1 * 2^(32*(A%base))) := by
  refine ⟨fun i => if i=0 then 2^(32*(A%base)) else 0, ?_, ?_⟩
  · intro i _
    by_cases hi : i=0 <;> simp [hi,digit_zero]
  simp [hn]

theorem Series.add {X Y : ℕ} (hh : h ≤ n)
    (l : Series h (A % bound h) X) (r : Series (n-h) (A >>> (64*h)) Y) :
    Series n A (X+Y) := by
  obtain ⟨f,hf,rfl⟩ := l
  obtain ⟨g,hg,rfl⟩ := r
  refine ⟨fun i => if i < h then f i else g (i-h),?_,?_⟩
  · intro i hi
    dsimp only
    split
    · rename_i lt
      simpa only [digit_low lt] using hf i lt
    · rename_i le
      simpa only [digit_high,Nat.add_sub_of_le (le_of_not_gt le)] using hg (i-h) (by omega)
  symm
  conv => lhs; rw [← Nat.add_sub_of_le hh, sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  exact sum_congr rfl fun i _ => by
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem poly_series (k : ℕ) (hn : 0 < n) (ho : StrictMonoOn (digit A) (range n)) :
    Series n A (poly k n A * 2^(32*(A%base))) := by
  induction k generalizing n A with
  | zero =>
    rw [poly,ite_eq_right hn.ne']
    exact Series.first hn
  | succ k ih =>
    rw [poly]
    split
    · rw [ite_eq_right hn.ne']
      exact Series.first hn
    rename_i large
    let h := n/2
    have hh : 0 < h := by unfold h;omega
    have hn' : h < n := by unfold h;omega
    have l : StrictMonoOn (digit (A % bound h)) (range h) := by
      intro i hi j hj hij
      rw [digit_low (mem_range.mp hi),digit_low (mem_range.mp hj)]
      exact ho (mem_range.mpr ((mem_range.mp hi).trans hn'))
        (mem_range.mpr ((mem_range.mp hj).trans hn')) hij
    have r : StrictMonoOn (digit (A >>> (64*h))) (range (n-h)) := by
      intro i hi j hj hij
      rw [digit_high,digit_high]
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      exact ho (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (by omega)
    have hl : A%base = A % bound h % base := by
      rw [← digit_zero,← digit_zero,digit_low hh]
    have le : A%base ≤ (A >>> (64*h))%base := by
      rw [← digit_zero,← digit_zero,digit_high,Nat.add_zero]
      exact (ho (mem_range.mpr hn) (mem_range.mpr hn') hh).le
    have hh₁ := ih hh l
    rw [← hl] at hh₁
    have hh₂ := ih (by omega : 0 < n-h) r
    dsimp only
    rw [add_mul,Nat.shiftLeft_eq,mul_assoc,← pow_add,← Nat.mul_add,
      Nat.sub_add_cancel le]
    exact Series.add hn'.le hh₁ hh₂

#print axioms poly_series
end CollatzLocal.CarryCheck
end
