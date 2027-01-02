module
public import D37DeltaIceMeltFive

/-! Stop the recorded adaptive prices after a prescribed number of slots. -/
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


def Test (p : Config) (r : Sheet) (f g : ℕ → ℚ) (N j : ℕ) : Prop :=
  2^24 / (3:ℚ)^p.m ≤ f j ∧
  525333/1000000 * (f j)^2 < p.adjust * tally (fun i => r.inc i * g (j+i)) (N-j)

instance (p : Config) (r : Sheet) (f g : ℕ → ℚ) (N j : ℕ) :
    Decidable (Test p r f g N j) := by unfold Test; infer_instance

def Budget (N : ℕ) (goal : ℕ → Prop) (m P k M U L : ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ j : ℕ, j < N ∧ Progress goal m (P+3*j) k M U L (f j)

variable {p : Config} {r : Sheet} {goal : ℕ → Prop} {P k M U L N : ℕ}

theorem trimStep {f g : ℕ → ℚ} (h : Conditions) (hp : selected p) (hr : Sound p r)
    (hn : N ≤ 66) (ht : ∀ j<N, Test p r f g N j)
    (source : Budget N goal p.m P k M U L f) :
    Budget N goal p.n (P+(basic p + r.offset)) (k+(p.n-p.m)) (M+p.m)
      (U+p.rise) (L+11) g := by
  obtain ⟨j,hj,B,hsize,old⟩ := source
  let T := tests p r goal (P+3*j) k M U L
  have cap : enlarged p.m B ≤ f j :=
    max_le hsize (ht j hj).1
  have zero : 0 ≤ enlarged p.m B :=
    le_trans (fraction_nonneg _ B) (le_max_left _ _)
  have high := (balance h hp hr old (N-j) (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero cap 2) (by norm_num))
  have cut := high.trans_lt (ht j hj).2
  rw [tally_range] at cut
  have pick : ∃ i ∈ range (N-j), fraction p.n (T i) ≤ g (j+i) := by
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

theorem trimSpend {f : ℕ → ℚ} {m : ℕ} {D : ℚ}
    (a : Budget N goal m P k M U L f) (he : ∀ i : ℕ, i < N → f i ≤ D) :
    Progress goal m (P+3*(N-1)) k M U L D := by
  obtain ⟨j,hj,B,hb,ha⟩ := a
  refine ⟨B,hb.trans (he j hj),?_⟩
  intro x hx hu hpos
  obtain ⟨W,hw,free,hit⟩ := ha _ hx hu hpos
  refine ⟨W,hw.trans ?_,free,hit⟩
  apply mul_le_mul_of_nonneg_right
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  · exact sum_nonneg (fun w _ => (bwt_pos w).le)


#print axioms trimStep
#print axioms trimSpend
end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Melt
end
