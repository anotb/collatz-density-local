module
public import D37AnchorSignal
public import D37AnchorScaling

/-! The exact charge for one of the seven bands. The first nonzero count
is enforced before division by its diagonal weight. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Allowance
open Finset _root_.CollatzLocal _root_.CollatzLocal.Five CollatzPosDens
open Hulls Tail NoiseRaw
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 20000
set_option exponentiation.threshold 6000
variable {r : ℕ} {xs : List NoiseRaw.Row}

theorem pieces (l : NoiseRaw.Row) (r n : ℕ) :
    AnchorRaw.tally l r n = ∑ i ∈ range n, AnchorRaw.charge l r i := by
  induction n with
  | zero => simp [AnchorRaw.tally]
  | succ n ih => rw [AnchorRaw.tally,ih,sum_range_succ]

theorem position (hr : r < 7) (l : NoiseRaw.Row) (i : ℕ)
    (ht : AnchorRaw.charge l r i ≤ AnchorRaw.offers r * 10^6)
    {f : ℝ} (hf : 0 ≤ f) (hz : i+1461 < AnchorRaw.heads r → f = 0)
    (he : f ≤ (AnchorRaw.peak r i:ℝ)/(16*10^10)) :
    (diagonal (65+r+1) (line l) i = 0 → f = 0) ∧
    f^2 / diagonal (65+r+1) (line l) i ≤ (AnchorRaw.charge l r i:ℝ)/10^9 := by
  by_cases hv : i+1461 < AnchorRaw.heads r
  · rw [hz hv,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]
    exact ⟨fun _ => rfl,by positivity⟩
  obtain ⟨_,hn,_,hh,_,_,hc,hk,_,hu⟩ := Anchor.schedule_ok r hr
  have hbp : ∀ r < 7, 0 < bound (65+r+1) := by decide +kernel
  have hp : 0 < heightAt (65+r+1) := by
    have := hbp _ hr
    unfold heightAt Fluctuation.rate
    positivity
  let c := AnchorRaw.heights r
  let a := field 160 l.offsets i
  let b := weight l.slopes i
  let q := AnchorRaw.low l r i
  let p := AnchorRaw.peak r i
  let v := AnchorRaw.charge l r i
  have ha : q = SlideRaw.low c a b := by
    simp only [q,a,b,AnchorRaw.low,field,weight,Nat.shiftRight_eq_div_pow,pow_mul,c]
  have hq : 0 < q := by
    by_contra! h
    have h0 : AnchorRaw.low l r i = 0 := Nat.eq_zero_of_le_zero h
    simp only [AnchorRaw.charge,h0,ite_eq_right hv,ite_true] at ht
    omega
  have ht' : heightAt (65+r+1) ≤ (c:ℝ)/1000 := by
    rw [hn,hh] at hk
    unfold heightAt Fluctuation.rate
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num),
      mul_comm _ (1000:ℝ),← mul_assoc]
    exact_mod_cast hk
  have hlow : (500:ℝ)*q / ((c:ℝ)^2 * 2^80) ≤ diagonal (65+r+1) (line l) i := by
    rw [ha]
    exact tally_floor hc a b hp ht'
  have hc' : 0 < c := hc
  have h₁ : 0 < (500:ℝ)*q / ((c:ℝ)^2 * 2^80) := by positivity
  have hn' : p^2*2^80*c^2*10^9 < v*((16*10^10)^2*500*q) := by
    rw [← Nat.div_lt_iff_lt_mul (by positivity)]
    have ev : v = 1 + p^2*2^80*c^2*10^9/((16*10^10)^2*500*q) := by
      unfold v AnchorRaw.charge
      simp only [ite_eq_right hv,ite_eq_right (show AnchorRaw.low l r i ≠ 0 from hq.ne')]
      rfl
    rw [ev,Nat.add_comm 1]
    exact Nat.lt_succ_self _
  have hreal : (p:ℝ)^2*2^80*(c:ℝ)^2*10^9 ≤ (v:ℝ)*((16*10^10)^2*500*(q:ℝ)) := by
    exact_mod_cast hn'.le
  refine ⟨fun h0 => ((h₁.trans_le hlow).ne' h0).elim,?_⟩
  refine (div_le_div_of_nonneg_left (sq_nonneg _) h₁ hlow).trans ?_
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hf he 2) h₁.le).trans ?_
  change ((p:ℝ)/(16*10^10))^2/(500*q/((c:ℝ)^2*2^80)) ≤ (v:ℝ)/10^9
  field_simp
  linarith only [hreal]

theorem spend (hc : ArcCover) (hv : ∀ r < 7, Anchor.Verifies r)
    (hh : ∀ r < 7, AnchorRaw.high xs r) : Later xs := by
  intro r hr a ha hb ξ hξ
  let l := recordAt xs (65+r)
  have ht : AnchorRaw.tally l r 1392 ≤ AnchorRaw.offers r * 10^6 := hh r hr
  rw [pieces] at ht
  have hp (i : ℕ) (hi : i ∈ range 1392) :
      (diagonal (65+r+1) (line l) i = 0 → ‖wave (616+stop (65+r+1)) ξ i‖ = 0) ∧
      ‖wave (616+stop (65+r+1)) ξ i‖^2 / diagonal (65+r+1) (line l) i ≤
        (AnchorRaw.charge l r i:ℝ)/10^9 := by
    have hu := (single_le_sum (fun j _ => Nat.zero_le (AnchorRaw.charge l r j)) hi).trans ht
    refine position hr l i hu (norm_nonneg _) (fun h => ?_)
      (Anchor.signal hc hr (hv r hr) ha hb hξ (mem_range.mp hi))
    obtain ⟨_,_,_,he,hw,_⟩ := Anchor.schedule_ok r hr
    rw [← he,zero_wave hw h,norm_zero]
  refine ⟨fun i hi => (hp i hi).1,(sum_le_sum fun i hi => (hp i hi).2).trans ?_⟩
  rw [← sum_div,← Nat.cast_sum]
  have h' : ((∑ i ∈ range 1392, AnchorRaw.charge l r i:ℕ):ℝ) ≤
      (AnchorRaw.offers r:ℝ)*10^6 := by exact_mod_cast ht
  exact (div_le_div_of_nonneg_right h' (by positivity : 0 ≤ (10:ℝ)^9)).trans_eq (by ring)

#print axioms position
#print axioms spend
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Allowance
end
