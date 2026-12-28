module
public import D37VariationRenew
public import D37NoiseGrid

/-! A short primitive profile suffices after the final count window.
One envelope works for all eight clocks and both initial count cuts. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6500

def coin (j : ℕ) : ℕ :=
  let k := min j 122
  let n := earlyNum 10840 10450 122 k
  (10^10*earlyDen 122 k+n-1)/n

theorem falling : Antitone coin := by
  have h : ∀ j < 122, coin (j+1) ≤ coin j := by decide +kernel
  refine antitone_nat_of_succ_le fun j => ?_
  rcases lt_or_ge j 122 with hl|hl
  · exact h j hl
  unfold coin
  rw [min_eq_right hl,min_eq_right (by omega : 122 ≤ j+1)]

theorem prices : ∀ j < 146, 39 ≤ j →
    0 < earlyNum 10840 10450 122 j ∧ 0 < earlyDen 122 j ∧
    10^10*earlyDen 122 j ≤ coin j * earlyNum 10840 10450 122 j := by decide +kernel

theorem cheap {j k : ℕ} (hj : 39 ≤ j) (hk : j ≤ k) {x : ResidueGroup k} (hx : IsUnit x) :
    ‖refLawDft k x‖ ≤ (coin j:ℝ)/10^10 := by
  let y := min k 145
  have hy : y < 146 := by unfold y; omega
  have hy' : 39 ≤ y := by unfold y; omega
  obtain ⟨hn,hd,hc⟩ := prices y hy hy'
  have hlo : earlyWeight 10840 10450 122 y ≤ Relax.weight k :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hp : 0 < earlyWeight 10840 10450 122 y :=
    div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
  have he : coin y = coin k := by
    unfold coin y
    rw [min_assoc,min_eq_right (by decide : (122:ℕ) ≤ 145)]
  have h : 1 / earlyWeight 10840 10450 122 y ≤ (coin y:ℝ)/10^10 := by
    rw [one_div,earlyWeight,inv_div,div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by positivity)]
    rw [mul_comm (earlyDen 122 y:ℝ)]
    exact_mod_cast hc
  rw [he] at h
  exact ((Variation.shortProfile k x hx).trans
    (one_div_le_one_div_of_le hp hlo)).trans (h.trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (falling hk)) (by positivity)))

def takeCost (m low : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => takeCost m low n + coin (m+1-(low+n))

def per (m : ℕ) (k : Fin 8) :=
  takeCost m (Calendar.first k).low ((Calendar.first k).high+1-(Calendar.first k).low)
def allCost (m : ℕ) :=
  per m 0 + per m 1 + per m 2 + per m 3 + per m 4 + per m 5 + per m 6 + per m 7

def quota (r : ℕ) : ℕ := if r=72 then 3446 else if r=73 then 885 else 400

theorem last_three : ∀ r < steps, 72 ≤ r →
    1429 ≤ mesh r ∧
    100 * (3*2^65*3^(mesh (r+1))) * bound (r+1) ≤ 82 * 2^(616+stop (r+1)) ∧
    41 * allCost (mesh r) ≤ 800 * 10^4 * quota r := by decide +kernel

theorem per_eq (m : ℕ) (k : Fin 8) :
    per m k = ∑ y ∈ Icc (Calendar.first k).low (Calendar.first k).high, coin (m+1-y) := by
  have he (l b : ℕ) : takeCost m l b = ∑ i ∈ range b, coin (m+1-(l+i)) := by
    induction b with
    | zero => simp [takeCost]
    | succ b ih => rw [takeCost,ih,sum_range_succ]
  rw [per,he]
  exact Finset.sum_bij' (fun i _ => (Calendar.first k).low+i) (fun i _ => i-(Calendar.first k).low)
    (fun i hi => by rw [mem_range] at hi; rw [mem_Icc]; omega)
    (fun i hi => by rw [mem_Icc] at hi; rw [mem_range]; omega)
    (fun i _ => by omega) (fun i hi => by rw [mem_Icc] at hi; omega)
    (fun _ _ => rfl)

theorem all_eq (m : ℕ) : allCost m = ∑ k, per m k := by
  rw [allCost,Fin.sum_univ_eight]

#print axioms falling
#print axioms cheap
#print axioms last_three
#print axioms per_eq
#print axioms all_eq
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
end
