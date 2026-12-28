module
public import D37NoiseLateLaw

/-! At a fixed suffix, different head counts have different terminal counts.
All charges can thus be summed against the terminal window itself. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime Hulls
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

theorem at_word (m : ℕ) (k : Fin 8) (v : BWord) :
    (∑ i ∈ range 1392,
      if (Calendar.first k).low ≤ i+ones v ∧ i+ones v ≤ (Calendar.first k).high
      then (coin (m+1-(i+ones v)):ℝ) else 0) ≤ (per m k:ℝ) := by
  let S := (range 1392).filter fun i =>
    (Calendar.first k).low ≤ i+ones v ∧ i+ones v ≤ (Calendar.first k).high
  have hi : Set.InjOn (fun i => i+ones v) S := fun _ _ _ _ he => Nat.add_right_cancel he
  have hs : S.image (fun i => i+ones v) ⊆ Icc (Calendar.first k).low (Calendar.first k).high := by
    intro j hj
    obtain ⟨i,h,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr (mem_filter.mp h).2
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun y => (coin (m+1-y):ℝ))
    hs (fun _ _ _ => Nat.cast_nonneg _)
  rw [sum_image hi] at he
  rw [← sum_filter,per_eq,Nat.cast_sum]
  exact he

theorem at_clock (H m : ℕ) (k : Fin 8) :
    ∑ i ∈ range 1392, chargeAt H m i k ≤ (per m k:ℝ)/10^10 := by
  simp only [chargeAt,endings,sum_filter,← sum_div]
  rw [sum_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have he := sum_le_sum (s:=allWords ((Calendar.first k).date-H))
    (fun v _ => at_word m k v)
  rw [sum_const,card_allWords,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  exact (mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 10^10)).trans_eq (by ring)

theorem at_all (H m : ℕ) :
    ∑ i ∈ range 1392, balance H m i ≤ (allCost m:ℝ)/(8*10^10) := by
  simp only [balance,← mul_sum]
  rw [sum_comm]
  have he := sum_le_sum (s:=univ) (fun k _ => at_clock H m k)
  rw [← sum_div,← Nat.cast_sum,← all_eq] at he
  exact (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 1/8)).trans_eq (by ring)

theorem cheap_slots {r : ℕ} (hr : r < steps) (hl : 72 ≤ r) :
    1429 ≤ mesh r ∧ heightAt (r+1) ≤ 82/100 ∧
    (allCost (mesh r):ℝ)/(8*10^10) * (41/100) ≤ (quota r:ℝ)/10^6 := by
  obtain ⟨hm,h1,h2⟩ := last_three r hr hl
  refine ⟨hm,?_,?_⟩
  · have h : (100:ℝ) * (3*2^65*3^(mesh (r+1))) * bound (r+1) ≤
        82 * 2^(616+stop (r+1)) := by exact_mod_cast h1
    rw [heightAt,rate,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h]
  have h : (41:ℝ) * allCost (mesh r) ≤ 800 * 10^4 * quota r := by exact_mod_cast h2
  linarith only [h]

theorem half_cap (d : Datum) {r : ℕ} (hr : r < steps) (hl : 72 ≤ r) (i : ℕ) :
    slicePrice d (r+1) i ≤ (41/100:ℝ)^2 := by
  have h := (cheap_slots hr hl).2.1
  have h0 : 0 ≤ heightAt (r+1) := by unfold heightAt rate; positivity
  let c := heightAt (r+1)
  let p := 751*(deposited d (stop (r+1)) i:ℝ)/(10^9*2^(stop (r+1)))
  have he : charge c p ≤ (c/2)^2 := by
    unfold charge
    nlinarith only [sq_nonneg (min p (c/2)-c/2)]
  exact he.trans (pow_le_pow_left₀ (by unfold c; positivity) (by unfold c; linarith only [h]) _)

#print axioms at_word
#print axioms at_clock
#print axioms at_all
#print axioms cheap_slots
#print axioms half_cap
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
end
