module
public import D37MeanSum

/-! The two certified daily totals give the two means before the early guard. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

def Endpoints : Prop := Edges anchor ∧
  ∀ t : ℕ, 67 ≤ t → t ≤ 138 → ∀ i < (Intake.tape t).n, Ticket anchor positions t i

def Daily : Prop := ∀ t : ℕ, 67 ≤ t → t ≤ 138 → Sale (actual t) t

def common : ℝ := (volume:ℝ)*2^187

theorem common_pos : 0 < common := mul_pos Vpos (by positivity)

private theorem zcast (a b : ℕ) : (↑(3^a*2^b:ℕ):ℝ) = (3:ℝ)^a*2^b := by
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem units : scale * common = 3*2^138*normal := by
  have hz : (Z:ℝ) = (3:ℝ)^37*2^76 := zcast 37 76
  have he (v : ℝ) : 3*2^65*3^37*(v*2^187) = 3*2^138*(v*2^38*(3^37*2^76)) := by ring
  rw [scale,common,normal,hz]
  exact he volume

theorem daily_price {t : ℕ} (ht : t ≤ 138) (b : ℕ) :
    (↑(3*due b t*2^(138-t):ℕ):ℝ)/common = scale*((due b t:ℝ)/normal/2^t) := by
  have hp : (0:ℝ)<normal*2^t := mul_pos normal_pos (by positivity)
  rw [div_div,← mul_div_assoc,div_eq_div_iff common_pos.ne' hp.ne']
  push_cast
  have ht' : (2:ℝ)^(138-t)*2^t=2^138 := by rw [← pow_add,Nat.sub_add_cancel ht]
  calc
    _ = (due b t:ℝ)*(3*(2^(138-t)*2^t)*normal) := by ring
    _ = _ := by rw [ht',← units]; ring

theorem invoice_eq (b : ℕ) :
    (invoice b 72:ℝ)/common = scale * ∑ t ∈ Icc 67 138, (due b t:ℝ)/normal/2^t := by
  have he (k : ℕ) : invoice b k =
      ∑ i ∈ range k, 3*due b (67+i)*2^(138-(67+i)) := by
    induction k with
    | zero => rw [invoice,sum_range_zero]
    | succ n ih => rw [invoice,ih,sum_range_succ]
  rw [he,Nat.cast_sum,sum_div,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,mul_sum]
  exact sum_congr rfl fun i hi => daily_price (by rw [mem_range] at hi;omega) b

theorem mean_bound (h : Stationary profile) (e : Endpoints) (d : Daily) {b : ℕ} (hb : b<2) :
    (target b:ℝ)/10^6 ≤ scale * ∑ u ∈ Intake.chosen, earn h b u.length (FourRoute.classNum u) := by
  refine le_trans (b:=(invoice b 72:ℝ)/common) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) common_pos, mul_comm (invoice b 72:ℝ)]
    norm_num only [common,show (10:ℝ)^6 = 1000000 by norm_num]
    exact_mod_cast sufficient b hb
  rw [invoice_eq,Intake.pay (earn h b)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => ?_) (by unfold scale;positivity)
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  exact date_lower h e.1 hu hb (e.2 t hl hu) (d t hl hu)

theorem mean_row (h : Stationary profile) (e : Endpoints) (d : Daily) {b : ℕ} (hb : b<2) :
    Row center 616 188 (upper b) ((target b:ℝ)/10^6) :=
  ⟨mesh h b,Intake.chosen,332,_,_,Intake.prefixes,receipts h hb,sets h b,
    mean_bound h e d hb⟩

theorem initials (h : Stationary profile) (e : Endpoints) (d : Daily) :
    ∀ j : ℕ, j=20 ∨ j=21 → (datum j).initial := by
  intro j hj
  rcases hj with rfl|rfl
  · exact mean_row h e d (b:=0) (by decide)
  exact mean_row h e d (b:=1) (by decide)

#print axioms daily_price
#print axioms mean_bound
#print axioms initials
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
