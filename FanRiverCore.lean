module
public import FanRiverCap
public import FanRiverBill
public import FanRiverTable
public import FanRiverSchedule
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

def Evidence : Prop := ∃ U : ℕ → ℕ, Profile.Checked rule U ∧ Profile.HasTotal rule U

theorem harvested {k : Kernel} {p : k.Rule} (h : Law p) (s : Warm) (l : Small)
    (w : Duration.Profile) {T M X W R F b : ℕ} (hT : 500≤T) (hX : 40≤X) (hu : X<T)
    (hW : 241*(T-X+6) ≤ 100*W) (hr : 2530+M+W≤R) (hF : F≤100000)
    (he : 100*F+20000≤89*T) (hx : 20+deficit*X ≤ speed*M)
    (hw : (b:ℝ)+25 ≤ (115/127)*T+speed*M+(exponent-115/127)*X)
    (hd : (b:ℝ)+20 ≤ exponent*T+speed*F) : 2^b ≤ (stock T R).card := by
  have h₀ := retained h hT hx
  have h₁ := root_bound s l hX hu hW hr
  have h₂ := top_bound w l hT hF he (show 2530+M≤R by omega)
  have hp : e (11-115/127*T-speed*M-(exponent-115/127)*X) ≤ e (-((b:ℝ)+14)) :=
    e_mono (by linarith only [hw])
  have hq : e (6-exponent*T-speed*F) ≤ e (-((b:ℝ)+14)) :=
    e_mono (by linarith only [hd])
  have ha := h₁.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
  have hc := h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)))
  have hs : 1/(2:ℝ)^14 ≤ (stock T R).card * e (-((b:ℝ)+14)) := by
    linarith only [h₀,ha,hc]
  rw [e_neg,e_add,e_nat,show e 14=(2:ℝ)^14 from e_nat 14,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at hs
  have he' : (2:ℝ)^b ≤ (stock T R).card := le_of_mul_le_mul_right hs (by positivity)
  exact_mod_cast he'

theorem source (ev : Evidence) (s : Warm) (l : Small) (w : Duration.Profile)
    {B h R : ℕ} (hb : 23000≤B) (hu : B≤34000) (hh : h≤B)
    (hp : 7*B ≤ 100*h) (hr : 9*B ≤ 2*R) :
    ∃ S : Finset ℕ, 2^(B-h) ≤ S.card ∧
      ∀ x ∈ S, 2^(B-2) ≤ x ∧ x < 2^(B+2) ∧ Odd x ∧ x%3 ≠ 0 ∧
        ∃ i ≤ R, collatzAccel^[i] x = 1 := by
  obtain ⟨U,hc,ht⟩ := ev
  obtain ⟨k,p,hl⟩ := law_of_profile hc ht
  obtain ⟨T,M,X,W,F,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ :=
    calendar hb hu hp hr
  refine ⟨stock T R,harvested hl s l w (by omega) h₂ h₃ h₄ h₅ h₆ h₇ h₈ ?_ ?_,?_⟩
  · rwa [Nat.cast_sub hh]
  · rwa [Nat.cast_sub hh]
  · intro x hx
    have hs := stock_good hx
    rw [← h₀,show B+2=T+4 by omega]
    exact hs

#print axioms source
end
end CollatzLocal.Narrow.DensityRoute.Port.River
end
