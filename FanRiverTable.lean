module
public import FanRiverFlow
public import FanSeedRiseRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.River
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Source Source.Contact
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open Profile.SeedRise

theorem law_of_profile {U : ℕ → ℕ} (hc : Profile.Checked rule U)
    (ht : Profile.HasTotal rule U) : ∃ (k : Kernel) (p : k.Rule), Law p := by
  let k : Kernel := ⟨463/500,speed,false,
    fun x _ => Profile.profile rule (463/500) U x,by norm_num,
    fun x _ h _ => ⟨Profile.profile_pos Profile.SeedRise.price hc h,
      Profile.profile_upper Profile.SeedRise.price hc x⟩⟩
  let p : k.Rule := Kernel.unrestricted hc Profile.SeedRise.price rfl rfl (fun _ _ => rfl)
  refine ⟨k,p,⟨rfl,rfl,rfl,rfl,trits,?_⟩⟩
  have h := Profile.weighted_total hc (by decide) ht (463/500)
  let f := Profile.profile rule (463/500) U
  change (879000000000000:ℝ) * (1+(2:ℝ)^(-(463/500:ℝ))) ≤
    (∑ x ∈ range (3*rule.n), f x) * (1610612736:ℝ) at h
  have he (x : ℕ) : k.value x 0 = f x :=
    Kernel.unrestricted_value (k:=k) (c:=rule) (s:=463/500) (U:=U)
      (fun _ _ => rfl) _ _
  have hh : (1:ℝ)/2 ≤ (2:ℝ)^(-(463/500:ℝ)) := by
    refine le_trans (b:=(2:ℝ)^(-(1:ℝ))) ?_ (e_mono (by norm_num))
    norm_num
  rw [Kernel.Rule.μ,Kernel.avg]
  simp only [he]
  change 0.002113 ≤ (∑ x ∈ range (3*rule.n), f x)/387420489
  linarith only [h,hh]

#print axioms law_of_profile
end
end CollatzLocal.Narrow.DensityRoute.Port.River
end
