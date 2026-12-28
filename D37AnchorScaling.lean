module
public import D37AnchorTotals
public import D37SpanPassed

/-! An adjustable diagonal bound. All errors in one conductor band use
the same factor. Only their final sum is constrained. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Allowance
open Finset _root_.CollatzLocal _root_.CollatzLocal.Five CollatzPosDens
open Hulls Tail NoiseRaw
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
set_option exponentiation.threshold 6000
variable {d : Datum} {r : ℕ} {l : Line} {v : ℝ} {xs : List NoiseRaw.Row}

def Aggregate (v : ℝ) (w f : ℕ → ℝ) : Prop :=
  (∀ i ∈ range 1392, w i = 0 → f i = 0) ∧
  (∑ i ∈ range 1392, f i ^ 2 / w i) ≤ v

def Test (r : ℕ) (l : Line) (v : ℝ) : Prop :=
  ∀ a, mesh r < a → a ≤ mesh (r+1) → ∀ ξ : ResidueGroup a, IsUnit ξ →
    Aggregate v (diagonal (r+1) l) (fun i => ‖wave (616+stop (r+1)) ξ i‖)

def account (r : ℕ) (l : Line) (hv : 0 < v) : Columns where
  counts := range 1392
  groups := {0}
  c := fun _ i => v * diagonal r l i
  pos := by
    intros
    exact mul_nonneg hv.le (diagonal_nonneg _ _ _)

theorem toDual {w f : ℕ → ℝ} (h : Aggregate v w f) (hv : 0 < v) :
    Dual (range 1392) (fun i => v*w i) f := by
  constructor
  · intro i hi he
    exact h.1 i hi ((mul_eq_zero.mp he).resolve_left hv.ne')
  have he (i : ℕ) : f i ^ 2 / (v*w i) = f i ^ 2 / w i / v := by
    rw [div_div,mul_comm v]
  simp only [he,← sum_div]
  exact (div_le_one hv).mpr h.2

theorem control (hv : 0 < v) (h : Test r l v) : Controls (account (r+1) l hv) r := by
  intro a hl hu ξ hξ x hx
  have ht := (dual_iff _ _ _ (fun i => mul_nonneg hv.le (diagonal_nonneg _ _ i))
    (fun _ => norm_nonneg _)).mp (toDual (h a hl hu ξ hξ) hv) x hx
  rw [Columns.relay,account]
  dsimp only
  rw [sum_singleton]
  exact Real.le_sqrt_of_sq_le ht

theorem toll (hv : 0 < v) (r : ℕ) (l : Line) (E : ℕ → ℝ) (he : ∀ i, 0 ≤ E i) :
    (account r l hv).toll E = v*(bank r l).toll E := by
  rw [payment r l E he,Columns.toll,account]
  dsimp only
  rw [sum_singleton,Real.sq_sqrt (sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg hv.le (diagonal_nonneg _ _ i)) (he i)),mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem priced_row (hd : validCell d) (hp : Receipts d xs) (hr : r < steps)
    (hv : 0 < v) (h : Test r (line (recordAt xs r)) v) :
    debit d r ≤ v * ((recordAt xs r).cap:ℝ) / 10^24 := by
  have he (i : ℕ) : 0 ≤ slicePrice d (r+1) i := by
    unfold slicePrice
    exact charge_nonneg (by unfold Fluctuation.rate; positivity) (by positivity)
  obtain ⟨hl,hn,hs,ha,_⟩ := hp
  refine (bill_upper hd hr (control hv h)).trans ?_
  rw [toll hv _ _ _ he,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (exact_payment hd hl (r+1)
    (schedule.2.2 r hr).2.2.2.2.1 _ (hs r hr) (member ha r (hr.trans_le hn))) hv.le

def Later (xs : List NoiseRaw.Row) : Prop :=
  ∀ r < 7, Test (65+r) (line (recordAt xs (65+r))) ((AnchorRaw.offers r:ℝ)/1000)
def Lower (j : ℕ) : Prop :=
  ∑ i ∈ range 46, debit (datum j) i ≤ (AnchorRaw.budget j:ℝ)/10^27

theorem reserve_sum (xs : List NoiseRaw.Row) (n : ℕ) :
    (AnchorRaw.reserve xs n:ℝ) =
      ∑ i ∈ range n, (AnchorRaw.rate (46+i):ℝ)*(recordAt xs (46+i)).cap := by
  induction n with
  | zero => simp [AnchorRaw.reserve]
  | succ n ih => rw [AnchorRaw.reserve,Nat.cast_add,ih,sum_range_succ,Nat.cast_mul]

theorem reserve_bound (hd : validCell d) (hp : Receipts d xs)
    (hm : Middle xs) (ht : Later xs) :
    ∑ i ∈ range 26, debit d (46+i) ≤ (AnchorRaw.reserve xs 26:ℝ)/10^27 := by
  rw [reserve_sum,sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  have hh : 46+i < steps := by unfold steps; omega
  let l := line (recordAt xs (46+i))
  have he : 0 < (AnchorRaw.rate (46+i):ℝ)/1000 ∧
      Test (46+i) l ((AnchorRaw.rate (46+i):ℝ)/1000) := by
    unfold l AnchorRaw.rate
    split
    next hh' =>
      rw [Nat.cast_ofNat,div_self (by norm_num : (1000:ℝ) ≠ 0)]
      exact ⟨zero_lt_one,hm _ (by omega) hh'⟩
    next h =>
      have hh' : 46+i-65 < 7 := by omega
      have ht' := ht _ hh'
      rw [Nat.add_sub_of_le (by omega : 65 ≤ 46+i)] at ht'
      have hp : ∀ r < 7, 0 < AnchorRaw.offers r := by decide +kernel
      exact ⟨div_pos (Nat.cast_pos.mpr (hp _ hh')) (by norm_num),ht'⟩
  exact (priced_row hd hp hh he.1 he.2).trans_eq (by ring)

theorem lift_budget {j : ℕ} (hd : validCell (datum j)) (hp : Receipts (datum j) xs)
    (hb : AnchorRaw.limit xs (AnchorRaw.budget j) (datum j).sigma)
    (ht : Later xs) (hm : Middle xs) (hl : Lower j) : Budget (datum j) := by
  let d := datum j
  have h : (AnchorRaw.budget j:ℝ) + (AnchorRaw.reserve xs 26:ℝ) +
      (3446^2+885^2+400^2)*(10:ℝ)^15 ≤ (d.sigma:ℝ)^2 * 10^15 := by
    exact_mod_cast (show _ ≤ _ from hb)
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
  change (∑ i ∈ range (46+26+1+1+1), debit d i) ≤ d.variance
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_add,Datum.variance]
  have hm' := reserve_bound hd hp hm ht
  change ∑ i ∈ range 46, debit d i ≤ _ at hl
  change ∑ i ∈ range 26, debit d (46+i) ≤ _ at hm'
  linarith only [hl,hm',e72,e73,e74,h]

#print axioms priced_row
#print axioms reserve_bound
#print axioms lift_budget
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Allowance
end
