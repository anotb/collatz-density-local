module
public import D37DeltaIceDualPay

/-! One decoder pass across a range of possible continuation prices.
For each residue use the witness at its highest failed price. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Melt
open Finset Encodable _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Decode (State Move Path History)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

open _root_.CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Dual
  (basic GoodPrice yieldAt)


def tally (w : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => tally w n + w n

theorem tally_range (w : ℕ → ℚ) (n : ℕ) :
    tally w n = ∑ j ∈ range n, w j := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

structure Sheet where
  offset : ℕ
  penalty : ℕ → ℚ
  inc : ℕ → ℚ
  enter : ℕ → ℚ
  leave : ℕ → ℚ

def Sheet.bits (r : Sheet) (j : ℕ) := r.offset + 3*j

def Slot (p : Config) (r : Sheet) (j : ℕ) : Prop :=
  GoodPrice p (r.bits j) (r.penalty j) ∧ 0 ≤ r.inc j ∧
    tally r.inc (j+1) ≤ yieldAt p (r.penalty j) ∧
    2^24 / (3:ℚ)^p.m ≤ r.enter j ∧
    525333/1000000 * (r.enter j)^2 <
      p.adjust * tally (fun i => r.inc i * r.leave (j+i)) (66-j)

def Sound (p : Config) (r : Sheet) := ∀ j : ℕ, j < 66 → Slot p r j

instance (p : Config) (r : Sheet) (j : ℕ) : Decidable (Slot p r j) := by
  unfold Slot GoodPrice
  infer_instance

variable {p : Config} {r : Sheet} {B : Finset ℕ}
  {goal : ℕ → Prop} {P k M U L : ℕ}

private theorem share (s : Finset ℕ) (T : ℕ → Finset ℕ) (n : ℕ)
    (w v : ℕ → ℚ) (h : ∀ x ∈ s.biUnion T, (∑ j ∈ s with x ∈ T j, w j) ≤ v x) :
    (∑ j ∈ s, w j * fraction n (T j)) ≤
       3 * (∑ x ∈ s.biUnion T, v x) / (2*3^n) := by
  have split (i : ℕ) (hi : i ∈ s) :
      w i * ((T i).card:ℚ) = ∑ x ∈ s.biUnion T, if x ∈ T i then w i else 0 := by
    have e : ((s.biUnion T).filter fun x => x ∈ T i) = T i := by
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2,
        fun hx => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hx⟩,hx⟩⟩
    rw [← sum_filter,e,sum_const,nsmul_eq_mul,mul_comm]
  have hx : (∑ j ∈ s, w j * ((T j).card:ℚ)) ≤ ∑ x ∈ s.biUnion T, v x := by
    rw [sum_congr rfl split,sum_comm]
    apply sum_le_sum
    intro x hmem
    rw [← sum_filter]
    exact h x hmem
  refine le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℚ) ≤ 3))
      (by positivity : (0:ℚ) ≤ 2*3^n))
  rw [mul_sum,sum_div]
  exact sum_congr rfl fun j _ => by unfold fraction; ring

def tests (p : Config) (r : Sheet) (goal : ℕ → Prop) (P k M U L i : ℕ) :=
  TestSet (Code.Dual.reduced p (r.bits i)) goal P k M U L

/-- The same upper bound for every layer together. The payment indexed by
a residue only uses the largest failed index at this residue. -/
theorem balance (h : Conditions) (hp : selected p) (hr : Sound p r)
    (old : Afford goal B p.m P k M U L) (N : ℕ) (hn : N ≤ 66) :
    p.adjust * (∑ i ∈ range N, r.inc i * fraction p.n (tests p r goal P k M U L i)) ≤
      525333/1000000 * (enlarged p.m B)^2 := by
  obtain ⟨g,A,Y,turn,ht,hc,⟨R⟩,basis⟩ := h p hp
  have ep := turn B
  have start (x : ℕ) (hx : ¬ 3 ∣ x) :
      ∃ b : Batch, Allocation g x b ∧ Measured A g x b := by
    let r := x%3^11
    let z := x/3^11
    have e : x = r + 3^11*z := (Nat.mod_add_div x _).symm
    have hr : ¬ 3 ∣ r := by
      intro hd
      apply hx
      rw [e]
      exact Nat.dvd_add hd (dvd_mul_of_dvd_left (show (3:ℕ) ∣ 3^11 by decide) z)
    obtain ⟨u,b⟩ := basis r (Nat.mod_lt _ (by decide)) hr
    rw [e]
    exact ⟨Lift.extendBatch u z,b.allocation ht z,b.measure ht z⟩
  let T := tests p r goal P k M U L
  let F := (range N).biUnion T
  let amount := fun y : ℕ => ∑ i ∈ range N with y ∈ T i, r.inc i
  have roots : ∀ y : ℕ, ∃ x : ℕ, ∃ d : Batch, y ∈ F →
      x % 3^p.n = y ∧ Allocation g x d ∧ amount y ≤ (deck d g x B).sample.value := by
    intro y
    by_cases hy : y ∈ F
    · let V := (range N).filter fun i => y ∈ T i
      have ne : V.Nonempty := by
        obtain ⟨i,hi,hyi⟩ := mem_biUnion.mp hy
        exact ⟨i,mem_filter.mpr ⟨hi,hyi⟩⟩
      let j := V.max' ne
      have hv : j ∈ V := max'_mem V ne
      obtain ⟨hjn, hT⟩ := mem_filter.mp hv
      obtain ⟨ok,_,pay,_⟩ := hr j (lt_of_lt_of_le (mem_range.mp hjn) hn)
      obtain ⟨x,hx,hu,hpos,bad⟩ := (mem_filter.mp hT).2
      obtain ⟨d,hd,hm⟩ := start x hu
      refine ⟨x,d,fun _ => ⟨hx,hd,?_⟩⟩
      have sub : V ⊆ range (j+1) := by
        intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le (le_max' V i hi))
      have hj : j < N := mem_range.mp hjn
      have first : amount y ≤ ∑ i ∈ range (j+1), r.inc i := by
        apply sum_le_sum_of_subset_of_nonneg sub
        intro i hi _
        have := mem_range.mp hi
        exact (hr i (by omega)).2.1
      rw [← tally_range] at first
      exact first.trans (pay.trans (Code.Dual.recorded ok hp hc R hd hm hpos old bad))
    · obtain ⟨d,_⟩ := start 1 (by decide)
      exact ⟨1,d,fun hfalse => (hy hfalse).elim⟩
  let f := fun y => (roots y).choose
  let b := fun y => (roots y).choose_spec.choose
  have witnesses (y : ℕ) (hy : y ∈ F) := (roots y).choose_spec.choose_spec hy
  have hi : Pool g F f b :=
    ⟨fun y hy => (witnesses y hy).1,fun y hy => (witnesses y hy).2.1⟩
  have lower := share (range N) T p.n r.inc
    (fun y => (ledger g B f b y).sample.value) (fun y hy => (witnesses y hy).2.2)
  exact (mul_le_mul_of_nonneg_left lower (checks hp).positive.le).trans (ledger_upper hi hp ep)

#print axioms balance

/-- The index records exactly the extra multiples of three spent so far. -/
def Ladder (goal : ℕ → Prop) (m P k M U L : ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ j : ℕ, j < 66 ∧ Progress goal m (P+3*j) k M U L (f j)

/-- Some affordable price has the target fraction on the next row.
Only the price index is adaptive. Ranks and clocks are unchanged. -/
theorem advance (h : Conditions) (hp : selected p) (hr : Sound p r)
    (source : Ladder goal p.m P k M U L r.enter) :
    Ladder goal p.n (P+(basic p + r.offset)) (k+(p.n-p.m)) (M+p.m)
      (U+p.rise) (L+11) r.leave := by
  obtain ⟨j,hj,B,hsize,old⟩ := source
  let T := tests p r goal (P+3*j) k M U L
  have cap : enlarged p.m B ≤ r.enter j :=
    max_le hsize (hr j hj).2.2.2.1
  have zero : 0 ≤ enlarged p.m B :=
    le_trans (fraction_nonneg _ B) (le_max_left _ _)
  have high := (balance h hp hr old (66-j) (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero cap 2) (by norm_num))
  have cut := high.trans_lt (hr j hj).2.2.2.2
  rw [tally_range] at cut
  have pick : ∃ i ∈ range (66-j), fraction p.n (T i) ≤ r.leave (j+i) := by
    by_contra! bad
    refine (not_le_of_gt cut) ?_
    apply mul_le_mul_of_nonneg_left _ (checks hp).positive.le
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    exact mul_le_mul_of_nonneg_left (bad i hi).le (hr i (by omega)).2.1
  obtain ⟨i,hi,hf⟩ := pick
  have := mem_range.mp hi
  refine ⟨j+i,by omega,T i,hf,?_⟩
  rw [show P+(basic p + r.offset)+3*(j+i) = P+3*j+Code.Dual.billBits p (r.bits i) by
    unfold Code.Dual.billBits Sheet.bits
    omega]
  exact afford_denied goal p.n (P+3*j+Code.Dual.billBits p (r.bits i)) (k+(p.n-p.m))
    (M+p.m) (U+p.rise) (L+11)

theorem spend {f : ℕ → ℚ} {m : ℕ} {D : ℚ}
    (a : Ladder goal m P k M U L f) (he : ∀ i : ℕ, i < 66 → f i ≤ D) :
    Progress goal m (P+195) k M U L D := by
  obtain ⟨j,hj,B,hb,ha⟩ := a
  refine ⟨B,hb.trans (he j hj),?_⟩
  intro x hx hu hpos
  obtain ⟨W,hw,free,hit⟩ := ha _ hx hu hpos
  refine ⟨W,hw.trans ?_,free,hit⟩
  apply mul_le_mul_of_nonneg_right
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  · exact sum_nonneg (fun w _ => (bwt_pos w).le)

#print axioms advance
#print axioms spend
end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Melt
end
