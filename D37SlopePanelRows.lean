module
public import D37SlopeData
public import D37PanelConclude

/-! The twenty slope inequalities are evaluated on one common signed
orbit row across levels 11 through 80. All arithmetic is integral. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.VectorRoot.Sweep.Panel.SlopeBook
open Batch

set_option maxRecDepth 18000
set_option maxHeartbeats 240000000
set_option exponentiation.threshold 45000000

def total (r x : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => total r x t + SlopeRaw.weights r (11+t) * (digit x (117+(11+t)))^2

def checkedRow (i : ℕ) : Prop :=
  ∀ r < 20, total r (block board.left i) 70 ≤ K^2 * SlopeRaw.cap r

instance (i : ℕ) : Decidable (checkedRow i) := by unfold checkedRow; infer_instance

def Certified (a n : ℕ) : Prop := ∀ i < n, checkedRow (a+i)

instance (a n : ℕ) : Decidable (Certified a n) := by unfold Certified; infer_instance

theorem Certified.join {a n k : ℕ} (f : Certified a n) (g : Certified (a+n) k) :
    Certified a (n+k) := by
  intro i hi
  by_cases h : i < n
  · exact f _ h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [← Nat.add_assoc]
  exact g j (by omega)

private theorem tile0 : Certified 0 27 := by decide +kernel
private theorem tile1 : Certified 27 27 := by decide +kernel
private theorem tile2 : Certified 54 27 := by decide +kernel
private theorem tile3 : Certified 81 27 := by decide +kernel
private theorem tile4 : Certified 108 27 := by decide +kernel
private theorem tile5 : Certified 135 27 := by decide +kernel
private theorem tile6 : Certified 162 27 := by decide +kernel
private theorem tile7 : Certified 189 27 := by decide +kernel
private theorem tile8 : Certified 216 27 := by decide +kernel
private theorem tile9 : Certified 243 27 := by decide +kernel
private theorem tile10 : Certified 270 27 := by decide +kernel
private theorem tile11 : Certified 297 27 := by decide +kernel
private theorem tile12 : Certified 324 27 := by decide +kernel
private theorem tile13 : Certified 351 27 := by decide +kernel
private theorem tile14 : Certified 378 27 := by decide +kernel
private theorem tile15 : Certified 405 27 := by decide +kernel
private theorem tile16 : Certified 432 27 := by decide +kernel
private theorem tile17 : Certified 459 27 := by decide +kernel
private theorem tile18 : Certified 486 27 := by decide +kernel
private theorem tile19 : Certified 513 27 := by decide +kernel
private theorem tile20 : Certified 540 27 := by decide +kernel
private theorem tile21 : Certified 567 27 := by decide +kernel
private theorem tile22 : Certified 594 27 := by decide +kernel
private theorem tile23 : Certified 621 27 := by decide +kernel
private theorem tile24 : Certified 648 27 := by decide +kernel
private theorem tile25 : Certified 675 27 := by decide +kernel
private theorem tile26 : Certified 702 27 := by decide +kernel

theorem rows : ∀ i < 729, checkedRow i := by
  have h : Certified 0 729 :=
    (Certified.join
      (Certified.join
        (Certified.join
          (Certified.join
            tile0
            (Certified.join
              tile1
              tile2))
          (Certified.join
            tile3
            (Certified.join
              tile4
              tile5)))
        (Certified.join
          (Certified.join
            tile6
            (Certified.join
              tile7
              tile8))
          (Certified.join
            (Certified.join
              tile9
              tile10)
            (Certified.join
              tile11
              tile12))))
      (Certified.join
        (Certified.join
          (Certified.join
            tile13
            (Certified.join
              tile14
              tile15))
          (Certified.join
            (Certified.join
              tile16
              tile17)
            (Certified.join
              tile18
              tile19)))
        (Certified.join
          (Certified.join
            tile20
            (Certified.join
              tile21
              tile22))
          (Certified.join
            (Certified.join
              tile23
              tile24)
            (Certified.join
              tile25
              tile26)))))
  intro i hi
  simpa only [Nat.zero_add] using h i hi

def winner (r : ℕ) : ℕ :=
  (0x120631405014c4510c3514c4d0f4450ec2d0d43811c270cc45 >>> (10*r)) % 1024

/-- Each integer cap is minimal for these rounded rows. -/
theorem tight : ∀ r < 20, winner r < 729 ∧
    K^2 * (SlopeRaw.cap r - 1) < total r (block board.left (winner r)) 70 := by
  decide +kernel

#print axioms rows
#print axioms tight
end CollatzLocal.VectorRoot.Sweep.Panel.SlopeBook
end
end
