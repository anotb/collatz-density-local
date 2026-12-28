module
public import D37PoolBin

/-! One exact integer recursion prices all four hundred preceding
arrival times. Every entry is rounded down separately at scale 2^17. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
open _root_.CollatzLocal.PoolRaw _root_.CollatzLocal.Batch Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 80000

variable {n a t r i k : ℕ}

def ways (n a : ℕ) : ℕ := ∑ j ∈ range 90, n.choose (a+j)

theorem ways_eq (n a : ℕ) : ways n a = ∑ i ∈ Icc a (a+89), n.choose i := by
  unfold ways
  refine sum_bij (fun j _ => a+j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact mem_Icc.mpr (by have := mem_range.mp hj;omega)
  · intro x _ y _ h
    omega
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  exact ⟨j-a,mem_range.mpr (by omega),by omega⟩

theorem ways_le (h : a+89 ≤ n) : ways n a ≤ 2^n := by
  rw [ways_eq,← Nat.sum_range_choose n]
  refine sum_le_sum_of_subset ?_
  intro j hj
  exact mem_range.mpr (by have := mem_Icc.mp hj;omega)

theorem ways_step (n : ℕ) (ha : 0 < a) :
    2*ways n a + n.choose (a-1) - n.choose (a+89) = ways (n+1) a := by
  let f := fun j => n.choose (a+j-1)
  have h : (∑ j ∈ range 90, f j) + n.choose (a+89) =
      ways n a + n.choose (a-1) := by
    have eq := (sum_range_succ f 90).symm.trans (sum_range_succ' f 90)
    have ee : (∑ i ∈ range 90, f (i+1)) = ways n a := by
      apply sum_congr rfl
      intro j _
      unfold f
      rw [show a+(j+1)-1=a+j by omega]
    rw [ee,show f 90=n.choose (a+89) by unfold f; rw [show a+90-1=a+89 by omega]] at eq
    exact eq
  have z : ways (n+1) a = (∑ j ∈ range 90, f j) + ways n a := by
    rw [ways,ways,← sum_add_distrib]
    exact sum_congr rfl (fun j _ => Nat.choose_succ_left n (a+j) (by omega))
  omega

def cutoff (n a t i : ℕ) := portion (n+(t-1-i)) (ways (n+(t-1-i)) a)

theorem collect_eq (t : ℕ) (ha : 0<a) (hb : a+89 ≤ n) :
    collect n a (n.choose (a-1)) (n.choose (a+89)) (ways n a) t =
      vec t (cutoff n a t) := by
  induction t generalizing n with
  | zero => simp [collect,vec]
  | succ t ih =>
    rw [collect,next_eq (by omega),next_eq hb,ways_step n ha,ih (by omega)]
    conv => rhs;rw [vec,sum_range_succ]
    refine congrArg₂ Nat.add (vec_congr ?_) ?_
    · intro i hi
      unfold cutoff
      rw [show n+1+(t-1-i) = n+(t+1-1-i) by omega]
    rw [cutoff,show n+(t+1-1-t)=n by omega]

theorem tape_eq (ha : 0<a) (hb : a+89≤n) : tape n a=vec 400 (cutoff n a 400) := by
  rw [tape,bin_eq,bin_eq,bin_eq,across_eq]
  exact collect_eq _ ha hb

theorem portion_le (ha : a+89≤n) : portion n (ways n a) ≤ 2^17 := by
  unfold portion
  exact (Nat.div_le_div_right (Nat.mul_le_mul_left _ (ways_le ha))).trans_eq
    (Nat.mul_div_cancel _ (by positivity))

theorem lengths : ∀ r < 20, ∀ k < 8,
    0 < left r k ∧ left r k+89 ≤ minLen r k := by decide +kernel

def cut (r k t : ℕ) := cutoff (minLen r k) (left r k) 400 t

theorem sheet_eq (hr : r<20) (hk : k≤8) :
    sheet r k = vec 400 (fun t => ∑ j ∈ range k, cut r j t) := by
  induction k with
  | zero => simp [sheet,vec]
  | succ k ih =>
    obtain ⟨ha,hb⟩ := lengths r hr k hk
    rw [sheet,ih (by omega),tape_eq ha hb]
    simp only [vec,sum_range_succ (n:=k),mul_add,sum_add_distrib,cut]

theorem read_eq (hr : r<20) (ht : t<400) :
    PoolRaw.read (sheet r 8) t = ∑ k ∈ range 8, cut r k t := by
  rw [sheet_eq hr (le_refl 8)]
  refine digit_vec ?_ ht
  intro i _
  have h : (∑ k ∈ range 8, cut r k i) ≤ ∑ _k ∈ range 8, 2^17 := by
    apply sum_le_sum
    intro k hk
    have hl := (lengths r hr k (mem_range.mp hk)).2
    exact portion_le (hl.trans (Nat.le_add_right ..))
  refine h.trans_lt ?_
  rw [sum_const,card_range]
  decide

#print axioms ways_eq
#print axioms ways_step
#print axioms tape_eq
#print axioms sheet_eq
#print axioms read_eq
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
end
