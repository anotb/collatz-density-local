module

public import Level.Count.Comparison.ActivePair
public import Level.Count.Forecast.ForecastProj

/-!
# Marked continuation at an intermediate odd count

Split the geometric series at the next count. Any finite collection
of binary words ending at that count selects distinct terms of the
outer series. This compares marked descendants without a clock
independence assumption on the starting address.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Active

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {F G : ℕ → ℝ}

noncomputable def branch (t q : ℕ) (u : BWord) (F : ℕ → ℝ) : ℝ :=
  rawTerm t u * suffixLaw q u.length F ((bsrc u t).num : ResidueGroup q)

private theorem bexp_join (a b : Word) : bexp (a ++ b) = bexp a ++ bexp b := by
  induction a with
  | nil => simp [bexp]
  | cons x a ih => simp only [List.cons_append, bexp, ih, List.append_assoc]

private theorem raw_join (t : ℕ) (u : BWord) (v : BWord) :
    rawTerm t (u ++ v) = rawTerm t u * rawTerm (↑(bsrc u t).num : ℚ) v := by
  rw [rawTerm_append]
  by_cases hv : BValid (t : ℚ) u
  · rw [(Rat.den_eq_one_iff _).mp hv]
  simp [rawTerm,hv]

theorem branch_sum (hF : ForecastTest F) (t q : ℕ) (u : BWord) :
    HasSum (fun w : {w : Word | w.length = q} =>
      rawTerm t (u ++ bexp w.1) * F (u ++ bexp w.1).length) (branch t q u F) := by
  let g := fun w : {w : Word | w.length = q} =>
    (if dyadicRed q ⟨off w.1, off_mem_dyadicRationals w.1⟩ =
        ((bsrc u t).num : ResidueGroup q) then
      ((2 : ℝ) ^ w.1.valSum)⁻¹ else 0) * F (u.length + w.1.valSum)
  have hs : Summable g := by
    refine (hF.summable q u.length).of_nonneg_of_le (fun w => ?_) (fun w => ?_)
    · unfold g
      exact mul_nonneg (by split <;> positivity) (hF _).1
    · unfold g
      exact mul_le_mul_of_nonneg_right (by split <;> first | exact le_rfl | positivity) (hF _).1
  have he : (fun w : {w : Word | w.length = q} =>
      rawTerm t (u ++ bexp w.1) * F (u ++ bexp w.1).length) =
      (fun w => rawTerm t u * (3 ^ q * g w)) := by
    funext w
    have hw : ones (bexp w.1) = q := (ones_bexp w.1).trans w.2
    have hx := head_bgeom q (bexp w.1)
    rw [bgeom_bexp] at hx
    rw [raw_join, rawTerm_head hw, List.length_append, bexp_length]
    simp only [g, hx, mul_assoc]
  rw [he]
  exact (hs.hasSum.mul_left ((3 : ℝ) ^ q)).mul_left (rawTerm t u)

theorem branch_nonneg (hF : ForecastTest F) (t q : ℕ) (u : BWord) : 0 ≤ branch t q u F := by
  rw [← (branch_sum hF t q u).tsum_eq]
  exact tsum_nonneg fun w => mul_nonneg (rawTerm_nonneg _ _) (hF _).1

theorem branch_split (hF : ForecastTest F) (t i k : ℕ) (u : BWord) :
    HasSum (fun w : {w : Word | w.length = i} => branch t k (u ++ bexp w.1) F)
      (branch t (i + k) u F) := by
  have hs := (waitAppendEquiv i k).hasSum_iff.mpr (branch_sum hF t (i + k) u)
  refine hs.prod_fiberwise fun w => ?_
  change HasSum (fun v : {v : Word | v.length = k} =>
    rawTerm t (u ++ bexp (w.1 ++ v.1)) * F (u ++ bexp (w.1 ++ v.1)).length)
    (branch t k (u ++ bexp w.1) F)
  simp only [bexp_join, ← List.append_assoc]
  exact branch_sum hF t k (u ++ bexp w.1)

theorem branch_cut (hF : ForecastTest F) (t k : ℕ) (u : BWord) {i : ℕ}
    {V : Finset BWord} (hV : ∀ v ∈ V, ones v = i ∧ v.getLast? = some true) :
    (∑ v ∈ V, branch t k (u ++ v) F) ≤ branch t (i + k) u F := by
  let g := fun v : {v // v ∈ V} =>
    (⟨bgeom v.1, (length_bgeom v.1).trans (hV v.1 v.2).1⟩ : {w : Word | w.length = i})
  have hi : Function.Injective g := by
    intro a b h
    have h' : bgeom a.1 = bgeom b.1 := congrArg Subtype.val h
    exact Subtype.ext ((bexp_bgeom (hV _ a.2).2).symm.trans
      ((congrArg bexp h').trans (bexp_bgeom (hV _ b.2).2)))
  have hs := branch_split hF t i k u
  refine le_trans (le_of_eq ?_) ((hs.summable.sum_le_tsum (V.attach.image g)
    (fun _ _ => branch_nonneg hF _ _ _)).trans_eq hs.tsum_eq)
  rw [sum_image hi.injOn, ← sum_attach V (fun v => branch t k (u ++ v) F)]
  exact sum_congr rfl fun v _ => by simp only [g, bexp_bgeom (hV _ v.2).2]

theorem branch_complement (hF : ForecastTest F) (hG : ForecastTest G) (t q : ℕ) (u : BWord)
    (he : ∀ S, F S + G S = 1) :
    branch t q u F + branch t q u G = branch t q u (fun _ => 1) := by
  have h := (branch_sum hF t q u).add (branch_sum hG t q u)
  simp only [← mul_add, he, mul_one] at h
  have h' := branch_sum (F := fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) t q u
  simp only [mul_one] at h'
  exact h.unique h'

end CollatzLocal.Narrow.Active
end

/-!
# A bounded clock test across one forecast comparison

At the next date a booked branch contributes its whole mass. The
complementary test can therefore only decrease when passing from
the unrestricted time law to the selected children. This charges
the new window by the same unmarked deletion as in scalar propagation.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Active

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {A : Finset BWord} {α : BWord → ℝ} {j q : ℕ} {F G : ℕ → ℝ}

theorem clock_proj (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j ≤ 256)
    (hq : curQ j ≤ q) (hF : ForecastTest F) :
    clock A α t j (waitAvg (q - curQ j) F) =
      booked A α t j + ∑ S ∈ window j, residueAvg q (fun x =>
        hist A α t j q S x * proj (curQ j) (suffixLaw q S F) x) := by
  rw [clock, add_comm, hist_pair_sum hA α t hj q (fun S => proj (curQ j) (suffixLaw q S F))]
  simp only [mark, suffixLaw_proj hq _ hF, residueReduction_intCast]

theorem mark_as_branches (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) (F : ℕ → ℝ) :
    mark A α t j F = ∑ u ∈ family A j, scale * α u * branch t (curQ j) u F := by
  exact sum_congr rfl fun u _ => by rw [branch, mul_assoc (scale * α u)]

theorem mark_next_le (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hj : j < 256) (hF : ForecastTest F) :
    mark A α t (j + 1) F ≤ ∑ u ∈ family A j, scale * α u * branch t (nextQ j) u F := by
  rw [mark_as_branches, family_sum hA hj.le]
  refine sum_le_sum fun u hu => ?_
  have hv (v : BWord) (hv : v ∈ block j u.length) :
      ones v = d (j + 1) - d j ∧ v.getLast? = some true :=
    ⟨(mem_block.mp hv).1, (mem_block.mp hv).2.1⟩
  have hb := branch_cut hF t (curQ (j + 1)) u hv
  rw [Nat.add_comm (d (j + 1) - d j), ← next_add hj] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (mul_nonneg scale_pos.le (hα j hj.le u hu).1))
  rw [mul_sum]
  exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hm j hj u hu v hv) scale_pos.le)
    (branch_nonneg hF _ _ _)

private theorem branch_sum_complement (A : Finset BWord) (α : BWord → ℝ) (t j q : ℕ)
    (hF : ForecastTest F) (hG : ForecastTest G) (he : ∀ S, F S + G S = 1) :
    (∑ u ∈ family A j, scale * α u * branch t q u F) +
      (∑ u ∈ family A j, scale * α u * branch t q u G) =
      (∑ u ∈ family A j, scale * α u * continuation t q u) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_add, branch_complement hF hG t q u he, branch, suffixLaw_one, continuation]

theorem mark_complement (A : Finset BWord) (α : BWord → ℝ) (t : ℕ) (hl : 30 ≤ j)
    (hF : ForecastTest F) (hG : ForecastTest G) (he : ∀ S, F S + G S = 1) :
    mark A α t j F + mark A α t j G = M A α t j := by
  rw [mark_as_branches, mark_as_branches, branch_sum_complement A α t j _ hF hG he, M,
    look_zero hl]
  simp only [value_zero]

theorem clock_next_le (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hl : 30 ≤ j) (hj : j < 256) (hF : ForecastTest F) :
    booked A α t j + (∑ S ∈ window j, residueAvg (nextQ j) (fun x =>
      hist A α t j (nextQ j) S x * suffixLaw (nextQ j) S F x)) ≤
      clock A α t (j + 1) F +
        ((∑ S ∈ window j, residueAvg (nextQ j) (fun x =>
          hist A α t j (nextQ j) S x * refDensity (nextQ j) x)) -
          (M A α t (j + 1) + drops A α t j)) := by
  let G := fun S => 1 - F S
  have hG : ForecastTest G := by
    intro S
    exact ⟨sub_nonneg.mpr (hF S).2, sub_le_self _ (hF S).1⟩
  have he (S : ℕ) : F S + G S = 1 := by unfold G; ring
  have hb : booked A α t (j + 1) = booked A α t j + drops A α t j := sum_range_succ _ _
  have h₁ := branch_sum_complement A α t j (nextQ j) hF hG he
  have h₂ := mark_complement A α t (show 30 ≤ j + 1 by omega) hF hG he
  have h₃ := mark_next_le hA hα hm t hj hG
  rw [clock, hb, hist_pair_sum hA α t hj.le (nextQ j) (fun S => suffixLaw (nextQ j) S F),
    hist_pair_sum hA α t hj.le (nextQ j) (fun _ => refDensity (nextQ j))]
  simp only [branch, continuation, mul_assoc] at h₁ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end CollatzLocal.Narrow.Active
end

/-!
# The score after restoring the native address

Apply the projection rule to the unrestricted reference density, then
price the first three raw masses at the corresponding projections.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Active

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {A : Finset BWord} {α : BWord → ℝ} {t : ℕ}

private theorem native_combine {k : ℕ} (G : ResidueGroup k → ℝ) (x : ResidueGroup k)
    (y : ℝ) (P : ℕ → ℝ) (hy : G x = y) (h₀ : proj 2003 G x = P 0)
    (h₁ : proj 2115 G x = P 1) (h₂ : proj 2235 G x = P 2) :
    nativeScore G x = y - forecastPenalty P := by
  rw [nativeScore, forecastPenalty, hy, h₀, h₁, h₂]

private theorem score_identity {D q : ℕ}
    (R : (ResidueGroup D → ℝ) → ResidueGroup q → ℝ) (x : ℕ → ResidueGroup q)
    (hproj : ∀ k F y, proj k (R F) y = R (proj (41 + k) F) y)
    (heval : ∀ (F : ResidueGroup D → ℝ) {s : ℕ},
      s % 3 ^ 41 = 23967703934892055739 → R F (x s) = F (s : ResidueGroup D))
    (F : ResidueGroup D → ℝ) (ha : t % 3 ^ 41 = 23967703934892055739) :
    nativeScore (R F) (x t) = F t - forecastPenalty (fun i => proj (d i) F t) := by
  have he (k i : ℕ) (hk : 41 + k = d i) :
      proj k (R F) (x t) = proj (d i) F t := by
    rw [hproj, heval _ ha, hk]
  exact native_combine (R F) (x t) (F t) (fun i => proj (d i) F t)
    (heval F ha) (he 2003 0 start_dates.1.symm)
    (he 2115 1 start_dates.2.1.symm) (he 2235 2 start_dates.2.2.1.symm)

-- Keep the two residue depths abstract while composing the projection
-- and initial-loss inequalities. This avoids reducing large cyclic groups.
private theorem entrance_core {D q : ℕ}
    (f : Finset BWord → (BWord → ℝ) → ResidueGroup D → ℝ)
    (R : (ResidueGroup D → ℝ) → ResidueGroup q → ℝ) (x : ℕ → ResidueGroup q)
    (hproj : ∀ k F y, proj k (R F) y = R (proj (41 + k) F) y)
    (heval : ∀ (F : ResidueGroup D → ℝ) {s : ℕ},
      s % 3 ^ 41 = 23967703934892055739 → R F (x s) = F (s : ResidueGroup D))
    (hl : ∀ {W : Finset BWord} {β : BWord → ℝ} {u : ℕ},
      Seed W → Weighted W β → 1 ≤ u →
      0.376 * (∑ S ∈ window 0, (1 - bmass (tails 0 2 S))) ≤ 0.745 →
      f W β u ≤ M W β u 0 + 0.745)
    (hp : ∀ {W : Finset BWord} {β : BWord → ℝ} {i : ℕ},
      Seed W → Weighted W β → Decreasing W β →
      ∀ u : ℕ, i ≤ 3 → B W β u i ≤ proj (d i) (f W β) u)
    (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (ht : 1 ≤ t) (ha : t % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (R (f A α)) (x t))
    (hd : 0.376 * (∑ S ∈ window 0, (1 - bmass (tails 0 2 S))) ≤ 0.745) :
    5.02 ≤ total A α t 0 - forecastPenalty (B A α t) := by
  rw [total_zero]
  rw [score_identity R x hproj heval _ ha] at hs
  exact forecast_entrance (P := fun i => proj (d i) (f A α) t) hs
    (hl hA hα ht hd) (fun i hi => hp hA hα hm t hi.le)

set_option exponentiation.threshold 2500 in
/-- Any extension of the entrance weights, allowing decreases, pays at
most the three projection penalties appearing in the native score. -/
theorem entrance (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (ht : 1 ≤ t) (ha : t % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine t))
    (hd : 0.376 * (∑ S ∈ window 0, (1 - bmass (tails 0 2 S))) ≤ 0.745) :
    5.02 ≤ total A α t 0 - forecastPenalty (B A α t) :=
  entrance_core (A := A) (α := α) (t := t) (D := 2400) (q := 2359)
    fine restrictNative upperFine proj_restrictNative (@restrictNative_upperFine)
    (@first_loss) (@raw_proj) hA hα hm ht ha hs hd

end CollatzLocal.Narrow.Active
end
