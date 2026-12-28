module
public import D37PremiumBands

/-! One row pays for the entire opening. Its standard deviation can
now be taken to be 0.229. All frequency tests are unconditional. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Premium
open Finset _root_.CollatzLocal _root_.CollatzLocal.Five CollatzPosDens
open Hulls Tail NoiseRaw
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 23000
set_option exponentiation.threshold 6500
variable {r : ℕ}

def relaxed : Datum := { datum 20 with sigma := 229000 }

theorem pieces (l : NoiseRaw.Row) (r n : ℕ) :
    PremiumRaw.tally l r n = ∑ i ∈ range n, PremiumRaw.charge l r i := by
  induction n with
  | zero => simp [PremiumRaw.tally]
  | succ n ih => rw [PremiumRaw.tally,ih,sum_range_succ]

theorem position (hr : r < 46) (l : NoiseRaw.Row) (i : ℕ)
    (ht : PremiumRaw.charge l r i < 10^11)
    {f : ℝ} (hf : 0 ≤ f) (he : f ≤ (PremiumRaw.token (PremiumRaw.start r+1-i):ℝ)/10^10) :
    0 < diagonal (r+1) (line l) i ∧
    f^2 / diagonal (r+1) (line l) i ≤ (PremiumRaw.charge l r i:ℝ)/10^9 := by
  obtain ⟨_,_,hb,hk,_⟩ := early_grid r hr
  have hp : 0 < heightAt (r+1) := by
    unfold heightAt Fluctuation.rate
    positivity
  let c := PremiumRaw.ceiling r
  let a := field 160 l.offsets i
  let b := weight l.slopes i
  let q := PremiumRaw.low l r i
  let p := PremiumRaw.token (PremiumRaw.start r+1-i)
  let v := PremiumRaw.charge l r i
  have hc : 0 < c := (PremiumRaw.rates r hr).2.2.2
  have ha : q = SlideRaw.low c a b := by
    simp only [q,a,b,PremiumRaw.low,field,weight,Nat.shiftRight_eq_div_pow,pow_mul,c]
  have hq : 0 < q := by
    by_contra! h
    have h0 : PremiumRaw.low l r i = 0 := Nat.eq_zero_of_le_zero h
    simp only [PremiumRaw.charge,h0,ite_true] at ht
    omega
  have ht' : heightAt (r+1) ≤ (c:ℝ)/1000 := by
    unfold heightAt Fluctuation.rate
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num),
      mul_comm _ (1000:ℝ),← mul_assoc]
    exact_mod_cast hk
  have hlow : (500:ℝ)*q / ((c:ℝ)^2 * 2^80) ≤ diagonal (r+1) (line l) i := by
    rw [ha]
    exact tally_floor hc a b hp ht'
  have h₁ : 0 < (500:ℝ)*q / ((c:ℝ)^2 * 2^80) := by positivity
  have hn' : p^2*2^80*c^2*10^9 < v*((10^10)^2*500*q) := by
    rw [← Nat.div_lt_iff_lt_mul (by positivity)]
    change p^2*2^80*c^2*10^9/((10^10)^2*500*q) < (if q=0 then 10^12 else
      1+p^2*2^80*c^2*10^9/((10^10)^2*500*q))
    rw [ite_eq_right hq.ne',Nat.add_comm 1]
    exact Nat.lt_succ_self _
  have hreal : (p:ℝ)^2*2^80*(c:ℝ)^2*10^9 ≤ (v:ℝ)*((10^10)^2*500*(q:ℝ)) := by
    exact_mod_cast hn'.le
  refine ⟨h₁.trans_le hlow,?_⟩
  refine (div_le_div_of_nonneg_left (sq_nonneg _) h₁ hlow).trans ?_
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hf he 2) h₁.le).trans ?_
  change ((p:ℝ)/10^10)^2/(500*q/((c:ℝ)^2*2^80)) ≤ (v:ℝ)/10^9
  field_simp
  linarith only [hreal]

theorem tested (hc : ArcCover) (hr : r < 46) :
    Allowance.Test r (line (recordAt set20 r)) ((PremiumRaw.price r:ℝ)/10^9) := by
  intro a ha hb ξ hξ
  let l := recordAt set20 r
  have ht : PremiumRaw.tally l r 1392 ≤ PremiumRaw.price r := (PremiumRaw.rates r hr).1
  rw [pieces] at ht
  have hp (i : ℕ) (hi : i ∈ range 1392) :
      0 < diagonal (r+1) (line l) i ∧
      ‖wave (616+stop (r+1)) ξ i‖^2 / diagonal (r+1) (line l) i ≤
        (PremiumRaw.charge l r i:ℝ)/10^9 := by
    have hu := (single_le_sum (fun j _ => Nat.zero_le (PremiumRaw.charge l r j)) hi).trans ht
    exact position hr l i (hu.trans_lt (PremiumRaw.rates r hr).2.2.1)
      (norm_nonneg _) (wave_short hc hr ha hb hξ i)
  refine ⟨fun i hi h0 => ((hp i hi).1.ne' h0).elim,(sum_le_sum fun i hi => (hp i hi).2).trans ?_⟩
  rw [← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)

theorem early_sum (n : ℕ) :
    (PremiumRaw.early n:ℝ) =
      ∑ i ∈ range n, (PremiumRaw.price i:ℝ)*(recordAt set20 i).cap := by
  induction n with
  | zero => simp [PremiumRaw.early]
  | succ n ih => rw [PremiumRaw.early,Nat.cast_add,ih,sum_range_succ,Nat.cast_mul]

theorem early_bound : ∑ i ∈ range 46, debit (datum 20) i ≤ (PremiumRaw.early 46:ℝ)/10^33 := by
  rw [early_sum,sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  have hv : 0 < (PremiumRaw.price i:ℝ)/10^9 :=
    div_pos (Nat.cast_pos.mpr (PremiumRaw.rates i hi).2.1) (by norm_num)
  exact (Allowance.priced_row (covers (Or.inl rfl)) paid20 (by unfold steps;omega) hv
    (tested _root_.CollatzLocal.Narrow.Trace.arc_cover hi)).trans_eq (by ring)

theorem budget : Budget relaxed := by
  let d := datum 20
  have hd := covers (j:=20) (Or.inl rfl)
  have h : (PremiumRaw.early 46:ℝ) + ((AnchorRaw.reserve set20 26:ℝ) +
      (3446^2+885^2+400^2)*10^15)*10^6 ≤ (229000:ℝ)^2 * 10^21 := by
    exact_mod_cast PremiumRaw.fit
  have e72 : debit d 72 ≤ ((3446:ℝ)/10^6)^2 := by
    have h' := Tail.late_bill hd (by decide : 72 < steps) le_rfl
    rw [show Tail.quota 72 = 3446 by decide,Nat.cast_ofNat] at h'
    exact h'
  have e73 : debit d 73 ≤ ((885:ℝ)/10^6)^2 := by
    have h' := Tail.late_bill hd (by decide : 73 < steps) (by decide)
    rw [show Tail.quota 73 = 885 by decide,Nat.cast_ofNat] at h'
    exact h'
  have e74 : debit d 74 ≤ ((400:ℝ)/10^6)^2 := by
    have h' := Tail.late_bill hd (by decide : 74 < steps) (by decide)
    rw [show Tail.quota 74 = 400 by decide,Nat.cast_ofNat] at h'
    exact h'
  change (∑ i ∈ range (46+26+1+1+1), debit d i) ≤ ((229000:ℝ)/10^6)^2
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_add]
  have hm := Allowance.reserve_bound hd paid20 both_middle.1 Allowance.both_high.1
  have hl := early_bound
  change ∑ i ∈ range 46, debit d i ≤ _ at hl
  change ∑ i ∈ range 26, debit d (46+i) ≤ _ at hm
  linarith only [hl,hm,e72,e73,e74,h]

theorem noise : Noise relaxed := by
  refine noise_of_bands (d:=relaxed) (rows_checked 20 (by decide)) ?_
  exact ⟨steps,mesh,stop,schedule.1.trans (by decide +kernel),schedule.2.1,
    fun i hi => (schedule.2.2 i hi).1.le,
    fun i hi => (schedule.2.2 i hi).2.2.2.1,budget⟩

#print axioms tested
#print axioms early_bound
#print axioms budget
#print axioms noise
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Premium
end
