module

public import Level.Five.MarkedStreamCore
public import Level.Five.VisitTailFair
public import Level.Five.ParentPair

/-!
# Bounded tests of independent geometric waiting times

The lifting operation composes exactly. At a cutoff the waiting-time CDF
is the fair binary mass of streams containing enough ones.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

def ForecastTest (F : ℕ → ℝ) : Prop := ∀ t, 0 ≤ F t ∧ F t ≤ 1

noncomputable def waitAvg (k : ℕ) (F : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑' w : {w : Word | w.length = k}, ((2 : ℝ) ^ (w : Word).valSum)⁻¹ * F (t + w.1.valSum)

variable {F G : ℕ → ℝ}

theorem ForecastTest.summable (hF : ForecastTest F) (k t : ℕ) :
    Summable (fun w : {w : Word | w.length = k} =>
      ((2 : ℝ) ^ (w : Word).valSum)⁻¹ * F (t + w.1.valSum)) :=
  (Marked.geometric_total k).summable.of_nonneg_of_le
    (fun _ => mul_nonneg (by positivity) (hF _).1)
    (fun _ => mul_le_of_le_one_right (by positivity) (hF _).2)

theorem ForecastTest.avg (hF : ForecastTest F) (k : ℕ) : ForecastTest (waitAvg k F) := by
  intro t
  refine ⟨tsum_nonneg fun _ => mul_nonneg (by positivity) (hF _).1, ?_⟩
  exact ((hF.summable k t).tsum_le_tsum (fun _ =>
    mul_le_of_le_one_right (by positivity) (hF _).2)
    (Marked.geometric_total k).summable).trans_eq (Marked.geometric_total k).tsum_eq

theorem waitAvg_mono (hF : ForecastTest F) (hG : ForecastTest G) (k t u : ℕ)
    (h : ∀ i, F (t + i) ≤ G (u + i)) : waitAvg k F t ≤ waitAvg k G u :=
  (hF.summable k t).tsum_le_tsum (fun _ =>
    mul_le_mul_of_nonneg_left (h _) (by positivity)) (hG.summable k u)

@[simp] theorem waitAvg_zero (F : ℕ → ℝ) : waitAvg 0 F = F := by
  funext t
  rw [waitAvg, tsum_eq_single (⟨[], rfl⟩ : {w : Word | w.length = 0})]
  · simp
  · rintro ⟨w, hw⟩ hn
    exact (hn (Subtype.ext (List.length_eq_zero_iff.mp hw))).elim

def waitAppendEquiv (k n : ℕ) :
    {w : Word | w.length = k} × {w : Word | w.length = n} ≃
      {w : Word | w.length = k + n} where
  toFun p := ⟨p.1.1 ++ p.2.1, by
    have h₁ : p.1.1.length = k := p.1.2
    have h₂ : p.2.1.length = n := p.2.2
    simp only [Set.mem_ofPred_eq, List.length_append, h₁, h₂]⟩
  invFun w := by
    have h : w.1.length = k + n := w.2
    refine (⟨w.1.take k, ?_⟩, ⟨w.1.drop k, ?_⟩)
    · simp only [Set.mem_ofPred_eq, List.length_take, h, min_eq_left (Nat.le_add_right k n)]
    · simp only [Set.mem_ofPred_eq, List.length_drop, h, Nat.add_sub_cancel_left]
  left_inv p := by
    have hp : p.1.1.length = k := p.1.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (p.1.1 ++ p.2.1).take k = p.1.1
      exact List.take_left' hp
    · change (p.1.1 ++ p.2.1).drop k = p.2.1
      exact List.drop_left' hp
  right_inv w := Subtype.ext (List.take_append_drop k w.1)

theorem waitAvg_add (hF : ForecastTest F) (k n : ℕ) :
    waitAvg (k + n) F = waitAvg k (waitAvg n F) := by
  funext t
  have hs := hF.summable (k + n) t
  rw [← (waitAppendEquiv k n).summable_iff] at hs
  rw [waitAvg, ← (waitAppendEquiv k n).tsum_eq, waitAvg]
  symm
  refine HasSum.tsum_eq (hs.hasSum.prod_fiberwise fun u => ?_)
  change HasSum (fun v : {w : Word | w.length = n} =>
    ((2 : ℝ) ^ ((u : Word) ++ (v : Word)).valSum)⁻¹ * F (t + ((u : Word) ++ (v : Word)).valSum))
    (((2 : ℝ) ^ (u : Word).valSum)⁻¹ * waitAvg n F (t + (u : Word).valSum))
  simp only [Word.valSum_append, pow_add, mul_inv, mul_assoc, ← Nat.add_assoc]
  exact (hF.summable n (t + (u : Word).valSum)).hasSum.mul_left _

noncomputable def finishBy (t v : ℕ) : ℝ := if v ≤ t then 1 else 0

theorem finishBy_test (t : ℕ) : ForecastTest (finishBy t) := by
  intro v
  unfold finishBy
  split <;> norm_num

theorem waitAvg_finishBy (k L : ℕ) :
    waitAvg k (finishBy L) 0 = bmass ((allWords L).filter (fun w => k ≤ ones w)) := by
  have h := Marked.core_through (s := 0) (d := k) L 0 (by simp)
    (f := fun _ => 1) (by intro n; simp)
  let V := (allWords L).filter (fun w => k ≤ ones w)
  have hb : bmass V = (V.card : ℝ) * ((2 : ℝ) ^ L)⁻¹ := by
    unfold bmass
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun w hw => by rw [mem_allWords.mp (mem_filter.mp hw).1]
  apply Complex.ofReal_injective
  rw [hb, waitAvg, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_natCast, mul_comm]
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, sum_const,
    nsmul_eq_mul, mul_one] at h
  refine Eq.trans ?_ h.symm
  unfold Marked.core
  refine tsum_congr fun w => ?_
  by_cases he : w.1.valSum ≤ L <;> simp [Marked.term, Marked.through, finishBy, he]

end CollatzLocal.Narrow
end
