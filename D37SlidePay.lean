module
public import D37SlideRoot
public import D37NoiseApprove

/-! Exact integer comparison with each diagonal entry, including its
strict positivity on the bands where this test is used. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset _root_.CollatzLocal
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 6000

theorem slope_debit {r d a b : ℕ} {u f : ℝ}
    (hu : 0 < u) (hc : u ≤ (SlideRaw.ceiling r:ℝ)/1000) (hf : 0 ≤ f)
    (he : f ≤ (SlideRaw.total r d:ℝ)/(8*10^10)) (ht : SlideRaw.cost r d a b ≤ 10^9) :
    0 < slope u a b / 2^80 ∧
    f^2 / (slope u a b / 2^80) ≤ (SlideRaw.cost r d a b:ℝ)/10^9 := by
  let c := SlideRaw.ceiling r
  let q := SlideRaw.low c a b
  let p := SlideRaw.total r d
  let v := SlideRaw.cost r d a b
  have cp : 0 < c := by unfold c SlideRaw.ceiling; split <;> decide
  have qp : 0 < q := by
    by_contra! h
    have h0 := Nat.eq_zero_of_le_zero h
    change SlideRaw.low (SlideRaw.ceiling r) a b = 0 at h0
    simp [SlideRaw.cost,h0] at ht
  have hlow : (500:ℝ)*q / ((c:ℝ)^2 * 2^80) ≤ slope u a b / 2^80 := tally_floor cp _ _ hu hc
  have h₁ : 0 < (500:ℝ)*q / ((c:ℝ)^2 * 2^80) := by positivity
  have hn : p^2 * 2^80 * c^2 * 10^9 < v * ((8*10^10)^2 * 500 * q) := by
    rw [← Nat.div_lt_iff_lt_mul (by positivity)]
    change p^2*2^80*c^2*10^9/((8*10^10)^2*500*q) < (if q=0 then 10^9+1 else
      1+p^2*2^80*c^2*10^9/((8*10^10)^2*500*q))
    rw [ite_eq_right qp.ne']
    omega
  have hr : (p:ℝ)^2*2^80*(c:ℝ)^2*10^9 ≤ (v:ℝ)*((8*10^10)^2*500*(q:ℝ)) := by
    exact_mod_cast hn.le
  refine ⟨h₁.trans_le hlow,?_⟩
  refine (div_le_div_of_nonneg_left (sq_nonneg _) h₁ hlow).trans ?_
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hf he 2) h₁.le).trans ?_
  change ((p:ℝ)/(8*10^10))^2/(500*q/((c:ℝ)^2*2^80)) ≤ (v:ℝ)/10^9
  field_simp
  linarith only [hr]

theorem pieces (m r : ℕ) (row : NoiseRaw.Row) (n : ℕ) :
    SlideRaw.tally m r row n = ∑ i ∈ range n, SlideRaw.piece m r row i := by
  induction n with
  | zero => simp [SlideRaw.tally]
  | succ n ih => rw [SlideRaw.tally,ih,sum_range_succ]

theorem pay_band {r : ℕ} (row : NoiseRaw.Row) (m : ℕ)
    (ht : SlideRaw.tally m r row 1392 ≤ 10^9)
    (hu : 0 < heightAt (r+1)) (hc : heightAt (r+1) ≤ (SlideRaw.ceiling r:ℝ)/1000)
    (f : ℕ → ℝ) (hp : ∀ i, 0 ≤ f i)
    (he : ∀ i, f i ≤ (SlideRaw.total r (m+1-i):ℝ)/(8*10^10)) :
    Dual (range 1392) (diagonal (r+1) (line row)) f := by
  rw [pieces] at ht
  have h (i : ℕ) (hi : i ∈ range 1392) :
      0 < diagonal (r+1) (line row) i ∧
      (f i)^2 / diagonal (r+1) (line row) i ≤ (SlideRaw.piece m r row i:ℝ)/10^9 := by
    have hh : SlideRaw.piece m r row i ≤ 10^9 :=
      (single_le_sum (fun j _ => Nat.zero_le (SlideRaw.piece m r row j)) hi).trans ht
    unfold diagonal line weight field
    simp only [SlideRaw.piece,Nat.shiftRight_eq_div_pow,pow_mul] at hh ⊢
    exact slope_debit hu hc (hp i) (he i) hh
  refine ⟨fun i hi h0 => ((h i hi).1.ne' h0).elim,?_⟩
  refine (sum_le_sum (fun i hi => (h i hi).2)).trans ?_
  rw [← sum_div,← Nat.cast_sum,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast ht

#print axioms slope_debit
#print axioms pieces
#print axioms pay_band
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
