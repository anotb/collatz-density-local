module

public import Level.Count.Estimate.TwinAudit
public import Level.Count.Power.PowerGuardPacket
public import Level.Count.Power.PowerGuardPrice
public import Level.Count.Power.PowerGuardFace

/-!
# Separate prices for terminal coefficients and approximation errors

Choose a cut at any binary time supported by the known low bits.
The earlier errors use the original price at each remaining depth.
Only the final coefficients may benefit from a divisibility discount.
-/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Finset CollatzPosDens
open Five Five.Marked Five.Residual
open ArcInteger PowerLocal
noncomputable section

variable {s n t j i l u h b r δ Q : ℕ} {a : ℤ} {B : ℝ} {neg : Bool}

def row (Z : Row) (t j : ℕ) : ℂ := value (2^50) (Twin.A Z t j)

def radius (l t j : ℕ) : ℝ :=
  variation (1 / (2:ℝ)^(l+1)) t j + 256 / (R48 : ℝ)

theorem start (Z : Row) : row Z 0 0 = 1 := by
  norm_num [row,Twin.A,Trace.states_start,Trace.seed,value,Five.Baby.coord]

theorem residual_bound (hf : LiftCycle.Fits h neg r b)
    (hb : (2 : ℤ) ^ h ∣ a + b * 3 ^ s)
    (ha : |(2:ℝ)^u * a / 3^s - Trace.centre i l| ≤ 1 / (2:ℝ)^(l+1))
    (ht : t < u + h) (hj : j ≤ t + 1) :
    let Z := Trace.rotation i l u neg r
    ‖residual (-(2 ^ u * (a : ResidueGroup s))) (row Z) t j‖ ≤
      (Trace.pay l (Twin.A Z) Twin.inside t j : ℝ) / (2^50 : ℕ) := by
  let Z := Trace.rotation i l u neg r
  refine (residual_le_fee _ _ t j (W := fun k m => value R48 (Z k m))
    (E := radius l) hj ?_).trans ?_
  · intro k _
    rw [PowerGuard.Packet.phase hb ht]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (interval_phase ha u b t k) (Trace.rotation_close hf ht i l k))
  exact fee_bound (A := Twin.A Z) (Z := Z) (E := radius l)
    (by decide : 0 < (2:ℕ)^50) (by decide : 0 < R48)
    (fun t _ j _ => Trace.states_valid _ _ _ _) ht hj (Trace.variation_le l t (j-1))
    ((Trace.states_formed Z Twin.inside hj).paid _)

def bill (Z : Row) (l n : ℕ) (w v : ℕ → ℕ) : ℕ :=
  (∑ j ∈ range (n+1), (Twin.A Z n j).b * v j) +
    ∑ j ∈ range (n+1), Twin.debt Z l n j * w j

theorem sound {w v : ℕ → ℕ} (hn : n ≤ u+h) (hq : 0 < Q)
    (hf : LiftCycle.Fits h neg r b) (hb : (2 : ℤ) ^ h ∣ a + b * 3 ^ s)
    (ha : |(2:ℝ)^u * a / 3^s - Trace.centre i l| ≤ 1 / (2:ℝ)^(l+1))
    (hB : 0 < B)
    (hw : ∀ t < n, ∀ j ≤ t + 1, ‖future 1 (-(2 ^ u * (a : ResidueGroup s))) (t + 1) j‖ ≤
      (w j : ℝ) / Q * C s * B)
    (hv : ∀ j ≤ n, ‖future 1 (-(2 ^ u * (a : ResidueGroup s))) n j‖ ≤
      (v j : ℝ) / Q * C s * B)
    (hcost : 1000 * bill (Trace.rotation i l u neg r) l n w v ≤ δ * (2^50 * Q)) :
    ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ ≤ (δ:ℝ)/1000 * C s * B := by
  let Z := Trace.rotation i l u neg r
  let P : ℕ := 2^50
  let x := -(2 ^ u * (a : ResidueGroup s))
  let R := C s * B / (P * Q : ℝ)
  have hc := C_pos s
  have hp : (0 : ℝ) < P := by norm_num [P]
  have hk : (0 : ℝ) < Q := Nat.cast_pos.mpr hq
  have hr : 0 < R := by unfold R; positivity
  have prod {z y : ℂ} {m k : ℕ} (hz : ‖z‖ ≤ (m : ℝ) / P)
      (hy : ‖y‖ ≤ (k : ℝ) / Q * C s * B) :
      ‖z * y‖ ≤ ((m * k : ℕ) : ℝ) * R := by
    rw [norm_mul]
    refine (mul_le_mul hz hy (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul]
    unfold R
    ring
  have he : ‖clock 1 s x‖ = ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ := by
    simp only [clock,one_pow,dft_one,x,Seed.conjugate,Complex.norm_conj]
  rw [← he,clock_identity (norm_one : ‖(1 : ℂ)‖ = 1) x (row Z) (start Z) n]
  have total : (bill Z l n w v : ℝ) * R ≤ (δ:ℝ)/1000 * C s * B := by
    have hu : (bill Z l n w v : ℝ) ≤ (δ:ℝ)/1000 * (P * (Q:ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 1000),mul_comm]
      have hh : 1000 * bill Z l n w v ≤ δ * (P * Q) := hcost
      exact_mod_cast hh
    refine (mul_le_mul_of_nonneg_right hu hr.le).trans_eq ?_
    unfold R
    rw [mul_assoc, mul_div_cancel₀ _ (mul_pos hp hk).ne', mul_assoc]
  refine le_trans ?_ total
  rw [bill,← Twin.debt_sum]
  simp only [tally_eq,Nat.cast_add,Nat.cast_sum,add_mul,sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold rowPair
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    exact prod ((Trace.states_valid Z Twin.inside n j).norm P) (hv j (mem_range_succ_iff.mp hj))
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => (norm_sum_le _ _).trans
    (sum_le_sum fun j hj => ?_))
  have ht' := mem_range.mp ht
  have hj' := mem_range_succ_iff.mp hj
  exact prod (residual_bound hf hb ha (ht'.trans_le hn) hj') (hw t ht' j hj')

end
end CollatzLocal.Narrow.TwinClaim
end
