module
public import D37NoiseEnergy

/-! The guard stops at fixed bit dates for each of the trit bands. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset
noncomputable section
set_option maxHeartbeats 9500000
set_option maxRecDepth 32768
set_option exponentiation.threshold 7000

def mesh (i : ℕ) : ℕ :=
  ([340, 350, 360, 370, 380, 390, 400, 410, 420, 430, 440, 450, 460, 470, 480, 490, 500, 510, 520, 530, 540, 550, 560, 570, 580, 590, 600, 610, 620, 630, 640, 650, 660, 670, 680, 690, 700, 710, 720, 730, 740, 750, 760, 770, 780, 790, 800, 820, 840, 858, 876, 894, 916, 940, 964, 988, 1015, 1045, 1075, 1105, 1135, 1165, 1181, 1205, 1218, 1233, 1261, 1289, 1317, 1345, 1373, 1401, 1429, 1451, 1515, 1560] : List ℕ)[i]?.getD 0

def stop (i : ℕ) : ℕ :=
  ([0, 8, 25, 39, 56, 70, 89, 104, 119, 134, 153, 167, 181, 200, 214, 232, 245, 263, 276, 292, 310, 325, 342, 356, 373, 387, 406, 420, 438, 451, 470, 484, 498, 517, 531, 549, 562, 580, 593, 609, 627, 642, 659, 673, 690, 704, 723, 755, 787, 814, 841, 872, 905, 944, 982, 1021, 1062, 1110, 1158, 1207, 1254, 1299, 1326, 1364, 1383, 1408, 1454, 1495, 1543, 1585, 1628, 1673, 1719, 1753, 1855, 1927] : List ℕ)[i]?.getD 0

def bound (i : ℕ) : ℕ :=
  ([0, 5, 11, 3, 7, 2, 17, 9, 5, 3, 25, 7, 2, 17, 5, 21, 3, 13, 2, 2, 9, 5, 11, 3, 7, 2, 17, 5, 21, 3, 25, 7, 2, 17, 5, 21, 3, 13, 2, 2, 9, 5, 11, 3, 7, 2, 17, 21, 25, 9, 3, 17, 5, 9, 9, 17, 5, 7, 9, 25, 17, 3, 9, 9, 3, 7, 21, 2, 25, 5, 2, 3, 9, 5, 7, 11] : List ℕ)[i]?.getD 0

def steps : ℕ := 75

theorem schedule : mesh 0 = 340 ∧ mesh steps = 1560 ∧
    ∀ i < steps, mesh i < mesh (i+1) ∧ 37 ≤ mesh i ∧ mesh (i+1) ≤ 1560 ∧
        stop i ≤ stop (i+1) ∧ stop (i+1) ≤ 2000 ∧
        spacing (mesh (i+1)) (616+stop (i+1)) (bound (i+1)) := by
  decide +kernel

def slicePrice (d : Datum) (r i : ℕ) :=
  charge (rate (mesh r) (616+stop r)*bound r)
    (751*(deposited d (stop r) i:ℝ)/(10^9*2^(stop r)))

theorem grid_energy {d : Datum} (hd : validCell d) {r : ℕ} (hr : r < steps) (i : ℕ) :
    spread (mesh (r+1)) (head d (stop (r+1)) i (mesh (r+1))) ≤ slicePrice d (r+1) i := by
  obtain ⟨h,hq,_,_,hs,hc⟩ := schedule.2.2 _ hr
  rw [← hd.1] at hc
  have he := head_price hd (hq.trans h.le) hc hs i
  rw [hd.1] at he
  exact he

def Budget (d : Datum) : Prop :=
  ∑ i ∈ range steps, bill mesh (fun j => live d (stop j)) i ≤ d.variance

theorem budget_bands {j : ℕ} (hj : j=20 ∨ j=21) (h : Budget (datum j)) :
    Bands (datum j) := by
  refine ⟨steps,mesh,stop,schedule.1.trans ?_,schedule.2.1,
    fun i hi => (schedule.2.2 i hi).1.le,
    fun i hi => (schedule.2.2 i hi).2.2.2.1,h⟩
  rcases hj with h|h <;> rw [h] <;> decide +kernel

#print axioms schedule
#print axioms grid_energy
#print axioms budget_bands
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
