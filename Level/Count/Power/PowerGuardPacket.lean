module

public import Level.Count.Power.PowerGuardRow

/-!
# Pricing the last row separately from the residuals

The last row may benefit from a sharper estimate on its continuations.
All preceding rounding errors retain their original column prices.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard.Packet
open Finset
open Five.Baby (Point Inside origin coord)
open PowerLocal ArcInteger CollatzPosDens Five.Marked Five.Residual
noncomputable section

variable {a : ℤ} {s u h b n t j : ℕ} {B : ℝ} {F : Packet}

theorem phase (hb : (2 : ℤ) ^ h ∣ a + b * 3 ^ s) (ht : t < u + h) (j : ℕ) :
    turn (-(2 ^ u * (a : ResidueGroup s))) t j =
      circle (angle ((2 : ℝ) ^ u * a / 3 ^ s) u b t j) := by
  obtain ⟨k, hk⟩ := hb
  let m := (2 : ℤ) ^ (u+h-(t + 1)) * k
  have hm : (2 : ℤ) ^ (t + 1) * m = 2^u * (a + b*3^s) := by
    rw [hk, show m = (2 : ℤ) ^ (u+h-(t + 1)) * k by rfl,
      ← mul_assoc, ← pow_add, Nat.add_sub_of_le ht, pow_add, mul_assoc]
  have he : (m : ResidueGroup s) = 2 ^ u * a * (2⁻¹) ^ (t + 1) := by
    have hh := congrArg (fun q : ℤ => (q : ResidueGroup s)) hm
    push_cast at hh
    rw [three_pow_self_residueGroup, mul_zero, add_zero] at hh
    apply ((isUnit_two_residueGroup s).pow (t + 1)).mul_left_cancel
    rw [hh, mul_left_comm (2 ^ (t + 1)), two_pow_mul_inv_two_pow, mul_one]
  have hc : (2 : ℂ) ^ (t + 1) * m = 2^u * (a + b*3^s) := by exact_mod_cast hm
  rw [turn, neg_mul, mul_neg, neg_neg, ← he,
    ← show ((3^j * m : ℤ) : ResidueGroup s) = 3^j * m by push_cast; rfl,
    fxChar_intCast, circle, angle]
  congr 1
  push_cast
  have hm' : (m : ℂ) = 2^u * (a + b*3^s) / (2 : ℂ)^(t + 1) := by
    rw [eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), mul_comm]
    exact hc
  rw [hm']
  field_simp

def A (F : Packet) (t j : ℕ) : ℂ := value P (F.row t j)

def W (F : Packet) (t j : ℕ) : ℂ := value R48 (F.rot t j)

def E (F : Packet) (t j : ℕ) : ℝ := variation (1 / (F.d : ℝ)) t j + 32 / (R48 : ℝ)

theorem start (F : Packet) : F.A 0 0 = 1 := by
  norm_num [A,row,evolve,Orbit.atNat_eq,value,coord,P]

theorem res_bound (hd : 0 < F.d) (ht : t < F.u + h) (hj : j ≤ t + 1)
    (hb : (2 : ℤ) ^ h ∣ a + F.b * 3 ^ s)
    (ha : |(F.d : ℝ) * ((2 : ℝ) ^ F.u * a / 3 ^ s) - F.l| ≤ 1) :
    ‖residual (-(2 ^ F.u * (a : ResidueGroup s))) F.A t j‖ ≤ (F.charge t j : ℝ) / P := by
  refine (residual_le_fee _ _ t j (W := F.W) (E := F.E) hj ?_).trans ?_
  · intro k _
    have hd' : (0 : ℝ) < F.d := Nat.cast_pos.mpr hd
    have ha' : |(2 : ℝ) ^ F.u * a / 3 ^ s - (F.l : ℝ) / F.d| ≤ 1 / (F.d : ℝ) := by
      rw [← mul_div_cancel_left₀ ((2 : ℝ) ^ F.u * a / 3 ^ s) hd'.ne',← sub_div,
        abs_div,abs_of_pos hd']
      exact div_le_div_of_nonneg_right ha hd'.le
    rw [phase hb ht]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
      (interval_phase ha' F.u F.b t k) ?_)
    exact midpoint hd _ _ _ _ _ (Seed.root_ok _ _)
  refine fee_bound (A := F.row) (Z := F.rot) (E := F.E) (n := F.u + h) (by decide : 0 < P) (by decide : 0 < R48)
    (fun i _ k _ => F.row_ok i k) ht hj ?_ (F.paid t j)
  simpa only [Nat.cast_one,E] using Variation.bound hd (wobble_ok hd t (j-1))

theorem sound {w v : ℕ → ℕ} (hd : 0 < F.d) (hn : n ≤ F.u + h)
    (hb : (2 : ℤ) ^ h ∣ a + F.b * 3 ^ s)
    (ha : |(F.d : ℝ) * ((2 : ℝ) ^ F.u * a / 3 ^ s) - F.l| ≤ 1)
    (hB : 0 < B)
    (hw : ∀ t < n, ∀ j ≤ t + 1, ‖future 1 (-(2 ^ F.u * (a : ResidueGroup s))) (t + 1) j‖ ≤
      (w j : ℝ) / K * C s * B)
    (hv : ∀ j ≤ n, ‖future 1 (-(2 ^ F.u * (a : ResidueGroup s))) n j‖ ≤
      (v j : ℝ) / K * C s * B)
    (hcost : F.bill n w v < P * K) :
    ‖refLawDft s (2 ^ F.u * (a : ResidueGroup s))‖ < C s * B := by
  let x := -(2 ^ F.u * (a : ResidueGroup s))
  let R := C s * B / (P * K : ℝ)
  have hc := C_pos s
  have hp : (0 : ℝ) < P := by norm_num [P]
  have hk : (0 : ℝ) < K := by norm_num [K]
  have hr : 0 < R := by unfold R; positivity
  have prod {z y : ℂ} {m k : ℕ} (hz : ‖z‖ ≤ (m : ℝ) / P)
      (hy : ‖y‖ ≤ (k : ℝ) / K * C s * B) :
      ‖z * y‖ ≤ ((m * k : ℕ) : ℝ) * R := by
    rw [norm_mul]
    refine (mul_le_mul hz hy (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul]
    unfold R
    ring
  have he : ‖clock 1 s x‖ = ‖refLawDft s (2 ^ F.u * (a : ResidueGroup s))‖ := by
    simp only [clock,one_pow,dft_one,x,Seed.conjugate,Complex.norm_conj]
  rw [← he,clock_identity (norm_one : ‖(1 : ℂ)‖ = 1) x F.A F.start n]
  have total : (F.bill n w v : ℝ) * R < C s * B := by
    have hu : (F.bill n w v : ℝ) < P * (K : ℝ) := by exact_mod_cast hcost
    exact (mul_lt_mul_of_pos_right hu hr).trans_eq (mul_div_cancel₀ _ (mul_pos hp hk).ne')
  refine lt_of_le_of_lt ?_ total
  simp only [bill_eq,Nat.cast_add,Nat.cast_sum,add_mul,sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold rowPair
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    exact prod ((F.row_ok n j).norm P) (hv j (mem_range_succ_iff.mp hj))
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => (norm_sum_le _ _).trans
    (sum_le_sum fun j hj => ?_))
  have ht' := mem_range.mp ht
  have hj' := mem_range_succ_iff.mp hj
  exact prod (res_bound hd (ht'.trans_le hn) hj' hb ha) (hw t ht' j hj')

end
end CollatzLocal.Narrow.PowerGuard.Packet
end
