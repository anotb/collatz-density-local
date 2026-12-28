module
public import D37NoiseCylinder
public import D37NoiseGrid
public import Level.Five.GateNarrowErrorTriangle

/-! The energy available to the nonconstant trits, with the ambient and
conditional normalizations related explicitly. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

variable {q : ℕ} {d : Datum}

theorem reading (hq : 37 ≤ q) (f : ResidueGroup q → ℝ) :
    proj 37 f (↑address) = average q (fun u => f (↑(site u))) := by
  rw [select_proj_sum hq,average,indices,card_range,Nat.cast_pow,Nat.cast_ofNat,div_eq_inv_mul]
  simp only [site,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem spread_normalization (hq : 37 ≤ q) {f : ResidueGroup q → ℝ}
    (hf : pinned hq f) :
    3^37 * residueAvg q (fun z => (detail 37 q f z)^2) =
      spread q (fun u => f (↑(site u))) := by
  rw [← slice_total hq _ (centered_pin hf),reading hq,spread]
  refine congrArg (average q) (funext fun u => ?_)
  have he : residueReduction hq (↑(site u)) = residueReduction hq (↑address) := by
    rw [residueReduction_natCast,residueReduction_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (show site u%3^37 = address%3^37 from Nat.add_mul_mod_self_left ..)
  rw [detail,proj_self,proj_eq_of_residueReduction_eq hq f he,reading hq]

def centered (d : Datum) (s q i : ℕ) := detail 37 q (density d s i q)

theorem centered_energy (hq : 37 ≤ q) (hd : 37 ≤ d.lo) (s i : ℕ) :
    3^37 * residueAvg q (fun y => (centered d s q i y)^2) =
      spread q (head d s i q) := by
  rw [centered,spread_normalization hq (density_pin hd hq s i)]
  exact congrArg (spread q) (funext fun u => density_at hd s i q u)

theorem effective (hd : validCell d) {r : ℕ} (hr : r < steps) (i : ℕ) :
    residueAvg (mesh (r+1))
      (fun z => centered d (stop (r+1)) (mesh (r+1)) i z ^ 2) ≤ slicePrice d (r+1) i / 3^37 := by
  obtain ⟨h,hq,_⟩ := schedule.2.2 r hr
  have hl := hd.2.2.1
  rw [le_div_iff₀ (by positivity : (0:ℝ)<3^37),mul_comm,
    centered_energy (hq.trans h.le) (by omega : 37 ≤ d.lo)]
  exact grid_energy hd hr i

#print axioms reading
#print axioms spread_normalization
#print axioms centered_energy
#print axioms effective
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
