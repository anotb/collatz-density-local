module
public import D37MeanSimd

/-! The prefix family used for both rows. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Intake
open FourRoute hiding H
open Finset Peel _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def num (D : Tape) (i : ℕ) := D.a + 2*K*lane i D.q

variable {D : Tape} {t i j : ℕ}

theorem sound (hl : 67 ≤ t) (hu : t ≤ 138) (ok : accepts t D = true) :
    (∀ i, i+1 < D.n → num D (i+1) < num D i) ∧
    ∀ i < D.n, Has t 37 (num D i) ∧ num D i % 2 = 1 ∧
      num D i % K = (231286882018804460 * 2^t) % K := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨ha,hodd⟩,hr⟩,hmask⟩,hs⟩,ht⟩,he⟩ := ok
  obtain ⟨hb,hb'⟩ := lane_small hmask
  let v i := lane i D.q
  have hq : D.q = pack D.n v := as_lanes hb
  have hh (i : ℕ) (hi : i<D.n) : v i < H :=
    (hb' i hi).trans_lt (by decide +kernel : 4095 < H)
  have hfit : Bounded D.n v := fun i hi => (hh i hi).trans HB
  have hx : D.a * rep D.n + 2*K*D.q = pack D.n (num D) := by
    rw [pack_const,hq,pack_mul,pack_add]
    rfl
  constructor
  · have hh' (i : ℕ) (_hi : i<D.n) : shift D.n 1 v i + 1 < H := by
      have hm : shift D.n 1 v i ≤ 4095 := by
        rw [shift]
        split
        · exact hb' _ (by assumption)
        decide
      have : 4096 < H := by decide +kernel
      omega
    rw [hq,show 196=196*1 by decide,pack_shift hfit] at hs
    conv_lhs at hs => arg 2; rw [rep_eq,pack_add]
    have hm := compare hh' hh hs
    intro i hi
    have hh0 : v (i+1) < v i := by
      have h := hm i (by omega)
      rw [shift,Nat.add_comm 1,ite_eq_left hi] at h
      exact h
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hh0 (by decide : 0 < 2*K)) _
  have hm : 3*2^(t-2) ≤ 3*2^136 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hT : 3*2^(t-2) < 2^t := by
    have e : 2^t = 2^(t-2)*4 := by rw [show (4:ℕ)=2^2 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
    rw [e]
    have hp : 0 < 2^(t-2) := by positivity
    omega
  have hn (i : ℕ) (hi : i<D.n) : num D i < H := by
    have hb0 := hb' i hi
    unfold num K H
    omega
  rw [hx,pack_const (3*2^(t-2))] at ht
  have hw := compare hn (fun _ _ => hm.trans_lt (by decide +kernel : 3*2^136 < H)) ht
  rw [hx] at he
  intro i hi
  refine ⟨from_strip (by decide : 37 ≤ 37) (fun i hi => (hw i hi).trans hm)
    (fun i hi => (hw i hi).trans_lt hT) he i hi,?_,?_⟩
  · rw [num,Nat.mul_assoc,Nat.add_mul_mod_self_left,hodd]
  rw [num,Nat.mul_comm 2 K,Nat.mul_assoc,Nat.add_mul_mod_self_left,hr]

theorem decreasing (hl : 67 ≤ t) (hu : t ≤ 138) (hij : i < j) (hj : j < (tape t).n) :
    num (tape t) j < num (tape t) i := by
  have step := (sound hl hu (accepted t hl hu)).1
  induction j, hij using Nat.le_induction with
  | base => exact step i hj
  | succ j _ ih => exact (step j hj).trans (ih (by omega))

def members (t : ℕ) := (allWords t).filter fun v =>
  ones v=37 ∧ classNum v ∈ (range (tape t).n).image (num (tape t))

theorem member_spec {v : BWord} (hl : 67 ≤ t) (hu : t ≤ 138) (hv : v ∈ members t) :
    v.length=t ∧ ones v=37 ∧ v.getLast? = some true ∧ headResidue 37 v = ↑address := by
  obtain ⟨ht,ho,hn⟩ := mem_filter.mp hv
  rw [mem_allWords] at ht
  obtain ⟨i,hi,he⟩ := mem_image.mp hn
  obtain ⟨_,hodd,hres⟩ := (sound hl hu (accepted t hl hu)).2 i (mem_range.mp hi)
  rw [he] at hodd hres
  exact ⟨ht,ho,last_true hodd,residue (by rw [ht];exact hres)⟩

theorem match_num (hl : 67 ≤ t) (hu : t ≤ 138) :
    (members t).image classNum = (range (tape t).n).image (num (tape t)) := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hv).2.2
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨v,ht,hk,hv⟩ := ((sound hl hu (accepted t hl hu)).2 i (mem_range.mp hi)).1
  exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_allWords.mpr ht,hk,by rw [hv]; exact hx⟩,hv⟩

def chosen : Finset BWord := (Icc 67 138).biUnion members

theorem prefixes : Prefixes chosen := by
  constructor
  intro v hv
  obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hv
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  obtain ⟨ht',hs⟩ := member_spec hl hu hm
  exact ⟨by omega,by omega,hs⟩

theorem members_inj (t : ℕ) : Set.InjOn classNum ↑(members t) := by
  intro u hu v hv he
  obtain ⟨h1,h2,_⟩ := mem_filter.mp hu
  obtain ⟨h3,h4,_⟩ := mem_filter.mp hv
  exact classNum_inj ((mem_allWords.mp h1).trans (mem_allWords.mp h3).symm) (h2.trans h4.symm) he

theorem num_inj (hl : 67 ≤ t) (hu : t ≤ 138) :
    Set.InjOn (num (tape t)) ↑(range (tape t).n) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact (decreasing hl hu h (mem_range.mp hj)).ne he.symm |>.elim
  · exact h
  exact (decreasing hl hu h (mem_range.mp hi)).ne he |>.elim

theorem separated (s : Finset ℕ) : Set.PairwiseDisjoint ↑s members := by
  intro i _ j _ h
  refine disjoint_left.mpr fun v hi hj => h ?_
  exact (mem_allWords.mp (mem_filter.mp hi).1).symm.trans (mem_allWords.mp (mem_filter.mp hj).1)

theorem length : chosen.card = 23177 := by
  have he (k : ℕ) : number k = ∑ i ∈ range k, (tape (67+i)).n := by
    induction k with
    | zero => rfl
    | succ k ih => rw [number,ih,sum_range_succ]
  rw [chosen,card_biUnion (separated _)]
  have hc (j : ℕ) (hj : j ∈ Icc 67 138) : (members j).card=(tape j).n := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    rw [← card_image_of_injOn (members_inj j),match_num hl hu,
      card_image_of_injOn (num_inj hl hu),card_range]
  rw [sum_congr rfl hc,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,← he]
  exact census

theorem pay (F : ℕ → ℕ → ℝ) :
    (∑ u ∈ chosen, F u.length (classNum u)) =
      ∑ t ∈ Icc 67 138, ∑ i ∈ range (tape t).n, F t (num (tape t) i) := by
  rw [chosen,sum_biUnion (separated _)]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  rw [← sum_image (num_inj hl hu),← match_num hl hu,sum_image (members_inj t)]
  refine sum_congr rfl fun u hu' => ?_
  rw [(member_spec hl hu hu').1]

#print axioms sound
#print axioms prefixes
#print axioms length
#print axioms pay
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Intake
end
