module
public import D37NoiseChain

/-! The projections are exactly the prescribed averages on all native lifts. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def residue (q u v : ℕ) : ResidueGroup 1560 := (site u + 3^q*v : ℕ)
def row (q : ℕ) (x : Forecast) (u : ℕ) :=
  (∑ v ∈ range (lifts q), x (residue q u v)) / lifts q

private theorem flatten (n m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n*m), f i = ∑ j ∈ range m, ∑ i ∈ range n, f (i + n*j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp only [Nat.add_comm (n*m)]

theorem row_sum {q : ℕ} (hq : 37 ≤ q) (hr : q ≤ 1560) (f : Forecast) :
    ∑ u ∈ indices q, row q f u = (indices q).card * native f := by
  let n : ℕ := 3^(q-37)
  let m := lifts q
  have e : 3^(1560-37) = n*m := by
    unfold n m lifts
    rw [← pow_add,show q-37+(1560-q) = 1560-37 by omega]
  have r : ∑ i ∈ range (3^(1560-37)), f (↑address + (↑(3^37*i : ℕ) : Z)) =
      ∑ u ∈ range n, ∑ v ∈ range m, f (residue q u v) := by
    rw [e,flatten,sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [← Nat.cast_add]
    have h : address + 3^37*(u+n*v) = site u + 3^q*v := by
      unfold n
      rw [site,Nat.mul_add,← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hq,Nat.add_assoc]
    rw [h]
    rfl
  rw [native,select_proj_sum (by decide : 37 ≤ 1560),r]
  have hpow : (3:ℝ)^(1560-37) = (n:ℝ)*m := by exact_mod_cast e
  rw [hpow,indices,card_range]
  change (∑ u ∈ range n, (∑ v ∈ range m, f (residue q u v))/(m:ℝ)) =
    (n:ℝ)*(((n:ℝ)*m)⁻¹ * ∑ u ∈ range n, ∑ v ∈ range m, f (residue q u v))
  have hn : (0:ℝ) < n := by unfold n; positivity
  have hm : (0:ℝ) < m := by unfold m lifts; positivity
  rw [← sum_div]
  field_simp

theorem row_eq {q : ℕ} (hr : q ≤ 1560) (f : Forecast) (u v : ℕ) :
    row q f u = proj q f (residue q u v) := by
  have h0 : residueReduction hr (residue q u v) = residueReduction hr (↑(site u)) := by
    rw [residue,residueReduction_natCast,residueReduction_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (show (site u+3^q*v)%3^q = site u%3^q from Nat.add_mul_mod_self_left ..)
  rw [proj_eq_of_residueReduction_eq hr f h0,select_proj_sum hr,row,div_eq_inv_mul]
  simp only [residue,lifts,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]

theorem recover (q : ℕ) (f : Forecast) (u : ℕ) :
    (∑ v ∈ range (lifts q), f (residue q u v)) = (lifts q:ℝ)*row q f u :=
  (mul_div_cancel₀ _ (by unfold lifts; positivity : (lifts q:ℝ) ≠ 0)).symm

def entire (d : Datum) := signal d.origin d.h d.lo d.hi

theorem entire_at (d : Datum) (n : ℕ) : d.F n = entire d n := rfl

theorem lift_entire (d : Datum) (i v : ℕ) :
    d.F (site i + 3^d.q*v) = entire d (residue d.q i v) :=
  entire_at d (site i + 3^d.q*v)

theorem avg_entire (d : Datum) (i : ℕ) : d.avg i = row d.q (entire d) i := by
  unfold Datum.avg row
  exact congrArg (fun x : ℝ => x / (lifts d.q:ℝ)) (sum_congr rfl fun v _ => lift_entire d i v)

theorem noise {d : Datum} (hq : 37 ≤ d.q) (hr : d.q ≤ 1560) {a b : ℝ}
    (h : Account d.q 1560 (entire d) (entire d) a b)
    (ha : a ≤ d.variance) (hb : b ≤ d.reserve) : Noise d := by
  obtain ⟨x,r,_,hz,hx,hr',hpos,he⟩ := h
  refine ⟨fun i v => x (residue d.q i v),fun i v => r (residue d.q i v),
    row d.q (fun z => x z^2),row d.q r,?_,?_,fun i _ => ?_⟩
  · rw [row_sum hq hr]
    exact mul_le_mul_of_nonneg_left (hx.trans ha) (Nat.cast_nonneg _)
  · rw [row_sum hq hr]
    exact mul_le_mul_of_nonneg_left (hr'.trans hb) (Nat.cast_nonneg _)
  have hm : row d.q x i = 0 := by rw [row_eq hr x i 0,hz];rfl
  refine ⟨?_,?_,?_,(recover _ (fun z => x z^2) i).le,(recover _ r i).le,
    fun v _ => ⟨hpos _,?_⟩⟩
  · rw [row_eq hr _ i 0]
    exact proj_nonneg _ (fun z => sq_nonneg (x z)) _
  · rw [row_eq hr _ i 0]
    exact proj_nonneg _ hpos _
  · rw [recover d.q x i,hm,mul_zero]
  have hh := he (residue d.q i v)
  rw [proj_self,← row_eq hr] at hh
  rw [avg_entire,lift_entire,sub_le_iff_le_add]
  exact hh

#print axioms row_sum
#print axioms row_eq
#print axioms noise
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
