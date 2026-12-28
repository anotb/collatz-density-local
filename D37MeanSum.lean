module
public import D37MeanSales
public import D37MeanRead
public import D37MeanList

/-! Integration of all disjoint prefix payments on a fixed date. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open Finset FourRoute _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

variable {t i b : ℕ}

def edge (t n k : ℕ) : ℝ :=
  ((positive t k:ℝ)- (G:ℝ)*n*2^76)/((G:ℝ)*Z)

theorem edge_physical (t i k : ℕ) :
    edge t (Intake.num (Intake.tape t) i) k = physical t i k := by
  have he : Intake.num (Intake.tape t) i = numerator t i := rfl
  rw [edge,he,physical,negative,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

private theorem location_formula (t k : ℕ) (y : ℝ) :
    ((positive t k:ℝ) - (G:ℝ)*(y*2^t)*2^76)/((G:ℝ)*Z) =
      (center-y)*2^t/3^37 + (k:ℝ)*Seed.width 37 t / 512 := by
  unfold positive Seed.width center G Z Intake.K
  push_cast
  ring

theorem edge_formula (u : BWord) (k : ℕ) :
    edge u.length (classNum u) k =
      left center u + (k:ℝ) * Seed.width 37 u.length / 512 := by
  rw [edge,Tiny.class_real,left]
  exact location_formula u.length k (boff u:ℝ)

def valueAt (h : Stationary profile) (b t n k : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..edge t n k, (mesh h b).layer 37 t x

theorem readable (D : Mesh) (j t : ℕ) (r : ℝ) :
    D.Reads j t r (∫ x in (0:ℝ)..r, D.layer j t x) := by
  suffices he : ∃ a, D.Reads j t r a by
    obtain ⟨a,ha⟩ := he
    rw [D.read_integral ha]
    exact ha
  rcases le_or_gt r 0 with hl|hl
  · exact ⟨0,Or.inl ⟨hl,rfl⟩⟩
  rcases le_or_gt 8192 r with hr|hr
  · exact ⟨_,Or.inr (Or.inl ⟨hr,rfl⟩)⟩
  obtain ⟨k,hk,h1,h2⟩ := D.locate hl.le hr
  exact ⟨_,Or.inr (Or.inr ⟨k,hk,h1,h2.le,rfl⟩)⟩

theorem sets (h : Stationary profile) (b : ℕ) :
    (mesh h b).Sets center Intake.chosen
      (fun u => valueAt h b u.length (classNum u) 1)
      (fun u => valueAt h b u.length (classNum u) 511) := by
  intro u _
  constructor
  · have h1 := readable (mesh h b) 37 u.length (edge u.length (classNum u) 1)
    rw [show edge u.length (classNum u) 1 =
        left center u + Seed.width 37 u.length/512 by rw [edge_formula,Nat.cast_one,one_mul]] at h1
    dsimp only [valueAt]
    rw [edge_formula,Nat.cast_one,one_mul]
    exact h1
  have h2 := readable (mesh h b) 37 u.length (edge u.length (classNum u) 511)
  have he : edge u.length (classNum u) 511 =
      right center u-Seed.width 37 u.length/512 := by
    rw [edge_formula,right]
    push_cast
    ring
  rw [he] at h2
  dsimp only [valueAt]
  rw [he]
  exact h2

theorem credit_eq_value (h : Stationary profile) (e : Edges anchor)
    {k a : ℕ} (ha : Location anchor t i k a) (b : ℕ) :
    valueAt h b t (Intake.num (Intake.tape t) i) k =
      (endpointCredit anchor b t a:ℝ)/normal := by
  rw [valueAt,edge_physical]
  exact (mesh h b).read_integral (read_endpoint h e ha b)

theorem increasing (t i : ℕ) : physical t i 1 ≤ physical t i 511 := by
  have hp : positive t 1 ≤ positive t 511 := by
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_right _ (by omega)
  exact div_le_div_of_nonneg_right
    (sub_le_sub (Nat.cast_le.mpr hp) le_rfl) (mul_pos Gpos Zpos).le

theorem value_mono (D : Mesh) (t : ℕ) {x y : ℝ} (h : x ≤ y) :
    (∫ z in (0:ℝ)..x, D.layer 37 t z) ≤ ∫ z in (0:ℝ)..y, D.layer 37 t z := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (D.integ 37 t 0 x) (D.integ 37 t x y)]
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg h
  exact fun z _ => D.profile.nn 37 t z

theorem diff_as_real (h : Stationary profile) (e : Edges anchor)
    (hk : Ticket anchor positions t i) (b : ℕ) :
    valueAt h b t (Intake.num (Intake.tape t) i) 511 -
      valueAt h b t (Intake.num (Intake.tape t) i) 1 =
    (↑(endpointCredit anchor b t (rightKey (positions t i))-
      endpointCredit anchor b t (leftKey (positions t i))):ℝ)/normal := by
  obtain ⟨ha,hb,_⟩ := hk
  have hm : valueAt h b t (Intake.num (Intake.tape t) i) 1 ≤
      valueAt h b t (Intake.num (Intake.tape t) i) 511 := by
    rw [valueAt,valueAt,edge_physical,edge_physical]
    exact value_mono _ _ (increasing t i)
  rw [credit_eq_value h e ha,credit_eq_value h e hb,div_le_div_iff_of_pos_right normal_pos] at hm
  rw [credit_eq_value h e hb,credit_eq_value h e ha,←sub_div]
  have hp : endpointCredit anchor b t (leftKey (positions t i)) ≤
      endpointCredit anchor b t (rightKey (positions t i)) := by exact_mod_cast hm
  rw [Nat.cast_sub hp]

def earn (h : Stationary profile) (b t n : ℕ) :=
  (valueAt h b t n 511 - valueAt h b t n 1) / 2^t

theorem date_lower (h : Stationary profile) (e : Edges anchor) (ht : t≤138) (hb : b<2)
    (hk : ∀ i < (Intake.tape t).n, Ticket anchor positions t i) (hs : Sale (actual t) t) :
    (due b t:ℝ)/normal/2^t ≤
      ∑ i ∈ range (Intake.tape t).n, earn h b t (Intake.num (Intake.tape t) i) := by
  have hh := sale_bound h ht hb hk hs
  refine le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) normal_pos.le) (by positivity : 0≤(2:ℝ)^t)) ?_
  rw [Nat.cast_sum, sum_div, sum_div]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [earn,diff_as_real h e (hk i (mem_range.mp hi))])

#print axioms sets
#print axioms diff_as_real
#print axioms date_lower
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
