module
public import D37MeanMesh

/-! Converting the exact cumulative integral into terminal prices. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open Finset
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

variable {b i j t : ℕ} {f : ℕ → ℕ}

def area (f : ℕ → ℕ) (b j t i : ℕ) :=
  ∑ k ∈ range i, (pos f (k+1) - pos f k) * scaled f b j t k

theorem accum_area (h : Stationary f) (hi : i≤N) (b j t : ℕ) :
    (mesh h b).accum j t i = (area f b j t i:ℝ) / (volume*2^38) := by
  rw [Mesh.accum,area,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hkn := (mem_range.mp hk).trans_le hi
  rw [Nat.cast_mul,Nat.cast_sub (x_lt h k hkn).le,Mesh.height,read_mesh h b _ _ hkn.le]
  change ((pos f (k+1):ℝ)/G-(pos f k:ℝ)/G) *
    ((scaled f b j t k:ℝ) / (↑(volume*2^21:ℕ):ℝ)) = _
  norm_num [G,volume]
  ring

theorem mass_step (h : Stationary f) (hi : i < N) :
    mass (f (i+1)) = mass (f i) + (pos f (i+1) - pos f i) * ht f i :=
  (h.checked i hi).2.1

theorem terminal_area (h : Stationary f) (hb : b<2) (hj : 37≤j) (hJ : j<332) (hi : i ≤ N) :
    area f b j (stage j) i = mass (f i)*Settle.cash (upper b) j := by
  induction i with
  | zero => rw [area,sum_range_zero,h.left,Nat.zero_mul]
  | succ i ih =>
    have hn : i<N := hi
    rw [area,sum_range_succ,←area,ih hn.le,scaled,paid hb hj hJ (inside h hn).1,
      mass_step h hn,Nat.add_mul,Nat.mul_assoc]

theorem terminal_amount (h : Stationary f) (hb : b<2) (hj : 37≤j) (hJ : j<332) :
    (mesh h b).accum j (stage j) N = (Settle.cash (upper b) j:ℝ)/2^38 := by
  rw [accum_area h le_rfl,terminal_area h hb hj hJ le_rfl,h.total,Nat.cast_mul]
  have hv : (0:ℝ) < volume := by norm_num [volume]
  field_simp

theorem receipts (h : Stationary f) (hb : b<2) :
    (mesh h b).Receipts 332 616 (trimPay 188 (upper b) (clock 616)) := by
  refine ⟨by decide, Settle.room.le, ?_, ?_, ?_⟩
  · intro t _ i hi
    rw [read_mesh h b 332 t (show i ≤ N from Nat.le_of_lt hi),scaled]
    have hv : atCount b t 332 (partOf f i) = 0 := by
      by_cases ht : 67 ≤ t
      · exact above_limit ht ((min_le_left _ _).trans (show 315≤332 by decide)) b _
      by_cases hi : partOf f i < M
      · rw [atCount,forward (by omega : t<588) hi]
        have hz : mask t=0 ∧ payment t=0 :=
          (show ∀ k < 67, mask k = 0 ∧ payment k=0 by decide +kernel) t (by omega)
        simp [update,hz.1,hz.2,Batch.digit]
      exact at_outside _ _ _ (le_of_not_gt hi)
    rw [hv,Nat.mul_zero]
  · intro j hlow _ t htime hstage
    exact branches h hb (by omega) hstage
  intro j hj hJ
  change Paid _ _ _ ((mesh h b).accum j (stage j) N)
  rw [terminal_amount h hb hj hJ]
  exact Settle.terminal (by unfold upper; split <;> simp) hj hJ

#print axioms accum_area
#print axioms terminal_amount
#print axioms receipts
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
