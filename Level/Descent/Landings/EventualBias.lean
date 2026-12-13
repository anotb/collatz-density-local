module

public import Level.Descent.Density.Limit
import all Level.Descent.Density.Adjacent
import all Level.Descent.Density.Bias

/-!
# Adjacent changes above an arbitrary cutoff

Discard the first M complete binary blocks, then couple every later
block at the same depth. Only the intercept in the sublinear estimate
depends on M. This is enough to remove any fixed periodic weight.
-/

@[expose] public section
namespace CollatzLocal.Narrow.TailDensity

open Finset CollatzPosDens.Level.FixedTime Descent Fuse Fuse.Linear Fuse.Couple

def After (M : ℕ) (F : ℕ → Prop) : Prop :=
  ∀ x : ℕ, M ≤ x → (F (tmap x) ↔ F x)

variable {F : ℕ → Prop} {M k r c : ℕ}

private theorem read (hf : After M F) (hc : M ≤ c) (hr : r < 2 ^ k) (p : Pt) :
    lamp F (lift p (r + 2 ^ k * c)) = lamp F (lift (walk k r p) c) := by
  classical
  induction k generalizing r p with
  | zero =>
    rw [show r = 0 by simpa using hr]
    simp only [pow_zero, one_mul, zero_add, walk]
  | succ k ih =>
    have hr' : r / 2 < 2 ^ k := by rw [pow_succ] at hr; omega
    have h : M ≤ lift p (r + 2 ^ (k + 1) * c) := by
      have := Nat.le_mul_of_pos_left c (Nat.two_pow_pos (k + 1))
      have := Nat.le_mul_of_pos_left (r + 2 ^ (k + 1) * c) (by positivity : 0 < (3:ℕ)^p.1)
      unfold lift
      omega
    have eq : lamp F (tmap (lift p (r + 2 ^ (k + 1) * c))) =
        lamp F (lift p (r + 2 ^ (k + 1) * c)) := by simp only [lamp, hf _ h]
    have ht : r + 2 ^ (k + 1) * c = r % 2 + 2 * (r / 2 + 2^k * c) := by
      rw [mul_add, ← add_assoc, Nat.mod_add_div, pow_succ', mul_assoc]
    rw [← eq, ht, Descent.lift_read, walk]
    exact ih hr' _

private theorem block (hf : After M F) (hc : M ≤ c) (k : ℕ) :
    ∑ r ∈ range (2 ^ k), edge F (2 ^ k * c + r) ≤
      (2:ℝ)^k * survive k (0,0) (0,1) := by
  rw [survive, mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)]
  refine sum_le_sum fun r hr => ?_
  split
  · rename_i he
    have h₁ := read hf hc (mem_range.mp hr) (0,0)
    rw [he] at h₁
    have h := h₁.trans (read hf hc (mem_range.mp hr) (0,1)).symm
    simp only [lift, pow_zero, one_mul, zero_add] at h
    rw [edge, Nat.add_comm (2^k*c) r, Nat.add_comm _ 1, ← h, sub_self, abs_zero]
  · exact edge_small F _

private theorem blocks (hf : After M F) (k t : ℕ) :
    changes F (2 ^ k * (M + t)) ≤
      (2:ℝ)^k * M + (2:ℝ)^k * t * survive k (0,0) (0,1) := by
  induction t with
  | zero =>
    refine (sum_le_sum (s := range (2^k * (M + 0))) (g := fun _ => (1:ℝ))
      (fun i _ => edge_small F i)).trans_eq ?_
    simp
  | succ t ih =>
    rw [changes, ← Nat.add_assoc M t 1, Nat.mul_succ, sum_range_add, Nat.cast_succ]
    change changes F (2^k * (M + t)) + _ ≤ _
    exact (add_le_add ih (block hf (Nat.le_add_right M t) k)).trans_eq (by ring)

theorem variation (hf : After M F) : Sublinear (changes F) := by
  intro ε he
  let A := (2:ℝ)^5200 * (1 + ↑(gap (0,0) (0,1)) + size 0 (0,0) (0,1))
  obtain ⟨j,hj⟩ := exists_nat_gt (max 0 (A / ε))
  have hp : (0:ℝ) < j := (le_max_left _ _).trans_lt hj
  let k := j ^ 2
  have hs : survive k (0,0) (0,1) ≤ ε := by
    apply le_of_mul_le_mul_left _ hp
    have h := fair_tail (Nat.cast_pos.mp hp) (x := 0)
      (p := (0,0)) (q := (0,1)) (by simp [v]) (by simp [v])
    exact h.trans ((div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hj)).le
  refine ⟨(2:ℝ)^k * (M + ε), by positivity, fun n => ?_⟩
  let t := n / 2 ^ k + 1
  have hlo : n ≤ 2^k * t := (Nat.lt_mul_div_succ _ (Nat.two_pow_pos k)).le
  have hhi : (2:ℝ)^k * t ≤ n + (2:ℝ)^k := by
    have h : 2^k * t ≤ n + 2^k := by
      unfold t
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    exact_mod_cast h
  have hn : n ≤ 2 ^ k * (M + t) :=
    hlo.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have ht : 0 ≤ changes F n := sum_nonneg (fun _ _ => abs_nonneg _)
  rw [abs_of_nonneg ht]
  have hb : changes F n ≤ changes F (2 ^ k * (M + t)) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => abs_nonneg _)
  refine hb.trans ((blocks hf k t).trans ?_)
  linarith only [mul_le_mul hhi hs (survive_nonneg _ _ _) (by positivity)]

theorem periodic (hf : After M F) {g : ℕ → ℝ} {p : ℕ} {μ : ℝ} (hg : PeriodMean g p μ) :
    Sublinear (fun n => measured F g n - μ * tally F n) := by
  obtain ⟨W, h0, hw, B, hB, hW⟩ := Descent.periodic_antiderivative hg
  have hc : Sublinear (fun _ => B) :=
    Sublinear.bounded (B := B) (fun _ => (abs_of_nonneg hB).le)
  refine (hc.add ((variation hf).const_mul B)).of_le fun n => ?_
  rw [Descent.abel_identity F g W μ h0 hw]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (lamp_mem ..).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (lamp_mem ..).2).trans (hW n)
  rw [changes, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_sub_comm, mul_comm]
  exact mul_le_mul_of_nonneg_right (hW _) (abs_nonneg _)

theorem lanes (hf : After M F) {u : ℕ} (hr : r < u) :
    Sublinear fun n => (u:ℝ) * progression F u r n - tally F (u*n) := by
  refine ((periodic hf (lane_mean hr)).reindex u).congr fun n => ?_
  rw [measured_lane F hr, one_mul]

theorem dilations (hf : After M F) : Dilation F 2 ∧ Dilation F 3 := by
  have h₀ : Sublinear (fun n => progression F 2 0 n - tally F n) := by
    apply eventually_same F (a := fun i => 2*i+0) (b := id) (K := M)
    intro i hi
    simpa [tmap] using (hf (2*i) (by omega)).symm
  have h₁ : Sublinear (fun n => progression F 2 1 n - progression F 3 2 n) := by
    apply eventually_same F (a := fun i => 2*i+1) (b := fun i => 3*i+2) (K := M)
    intro i hi
    have he := hf (2*i+1) (by omega)
    rwa [show tmap (2*i+1) = 3*i+2 by unfold tmap; split <;> omega, iff_comm] at he
  have two : Dilation F 2 := by
    refine ⟨by decide, ((h₀.const_mul 2).sub (lanes hf (by decide : 0 < (2:ℕ)))).congr
      fun n => ?_⟩
    push_cast
    ring
  have h := (lanes hf (by decide : 1 < (2:ℕ))).add two.2
  refine ⟨two, by decide, (((h.const_mul (3/2)).sub (h₁.const_mul 3)).sub
    (lanes hf (by decide : 2 < (3:ℕ)))).congr fun n => ?_⟩
  push_cast
  ring

end CollatzLocal.Narrow.TailDensity
end
