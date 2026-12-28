module
public import D37ReweightData

/-! A single choice per full interval controls every constituent subinterval. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest.Reweight
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 35000


open CollatzLocal.Narrow.DensityRoute.Port.Variation.Joint
open Relax.Paid
noncomputable section

variable {Q : ℝ} {m n a D H : ℕ} {J : Finset ℕ} {A : Finset BWord}

theorem consume (u : ℕ) {i j : ℕ} (hi : i ≤ j) (z : ℕ) :
    (‖refLawDft j (z : ResidueGroup j)‖ / price u i)^2 ≤
    (‖refLawDft j (z : ResidueGroup j)‖ / price u j)^2 :=
  pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (positive u i).le)
    (div_le_div_of_nonneg_left (norm_nonneg _) (positive u j) (antitone_price u hi)) 2

theorem Weighted.extend (h : Weighted Q) (u : ℕ) (z : ℕ) (hz : ¬ 3 ∣ z) :
    (∑ s ∈ Icc 11 80, (‖refLawDft s (z : ResidueGroup s)‖ / price u s)^2) ≤ Q := by
  have hd : 3 ∣ (3:ℕ)^80 := dvd_pow_self 3 (by decide : 80 ≠ 0)
  have hu : ¬ 3 ∣ z % 3^80 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd z hd]
    exact mt Nat.dvd_of_mod_eq_zero hz
  refine le_trans ?_ (h u (z % 3^80) (Nat.mod_lt _ (by positivity)) hu)
  refine le_of_eq (sum_congr rfl fun s hs => ?_)
  have hd' : 3^s ∣ (3:ℕ)^80 := pow_dvd_pow _ (mem_Icc.mp hs).2
  have eq : ((z % 3^80 : ℕ) : ResidueGroup s) = (z : ResidueGroup s) := by
    rw [← ZMod.natCast_mod (z % 3^80) (3^s),Nat.mod_mod_of_dvd z hd',ZMod.natCast_mod]
  rw [eq]

theorem Weighted.control (h : Weighted Q) (u : ℕ)
    (ha : m < a) (han : a ≤ n) (hj : ∀ d ∈ J, d ≤ m ∧ Inside 11 80 m n d)
    (x : ResidueGroup n) (hx : IsUnit x) :
    (∑ d ∈ J, (‖lawFT (refDensity (n-d))
      (3^(n-a) * residueReduction (Nat.sub_le n d) x)‖ / price u (m+1-d))^2) ≤ Q := by
  have hx' := isResidueUnit_iff.mp ((isResidueUnit_iff_isUnit (by omega : 0 < n) x).mpr hx)
  have hi : Set.InjOn (fun d => a-d) J := by
    intro d hd e he hde
    have := (hj d hd).1
    have := (hj e he).1
    dsimp only at hde
    omega
  have hs : J.image (fun d => a-d) ⊆ Icc 11 80 := by
    intro u hu
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
    obtain ⟨_,h₁,h₂⟩ := hj d hd
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  refine le_trans ?_ (h.extend u x.val hx')
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun s => (‖refLawDft s (x.val : ResidueGroup s)‖ / price u s)^2) hs
    (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi]
  refine sum_le_sum fun d hd => ?_

  obtain ⟨hdm,hdl,hdr⟩ := hj d hd
  rw [reduce_law (by omega) han]
  exact consume u (by omega) _

def Control (J : Finset ℕ) (Q : ℝ) (m n : ℕ) : Prop :=
  ∀ i j, m ≤ i → i ≤ j → j ≤ n → ∀ a, i < a → a ≤ j →
    ∀ x : ResidueGroup j, IsUnit x →
    (∑ d ∈ J, (‖lawFT (refDensity (j-d))
      (3^(j-a) * residueReduction (Nat.sub_le j d) x)‖ / price (pick m n) (i+1-d))^2) ≤ Q


theorem priced (h : Weighted Q) (hj : ∀ d ∈ J, d ≤ m ∧ Inside 11 80 m n d) :
    Control J Q m n := by
  intro i j hi _ hn a ha hj' x hx
  refine h.control (pick m n) ha hj' (fun d hd => ?_) x hx
  obtain ⟨hdm,hl,hr⟩ := hj d hd
  exact ⟨by omega,by unfold Inside; omega⟩

theorem portion {i j : ℕ} (h : 7 ≤ m) (hm : m ≤ i) (hi : i ≤ j)
    (hj : j ≤ n) (hn : n ≤ D) (hA : A ⊆ allWords H)
    (ha : ∀ w ∈ A, ones w ∈ J) (hd : ∀ d ∈ J, 7 ≤ d ∧ d ≤ m)
    (hp : Control J Q m n) (hq : 0 ≤ Q) (z : ℕ) :
    let hk := (h.trans ((hm.trans hi).trans hj)).trans hn
    energy (detail i j (W z hk (refHead D A))) ≤
      Q * ∑ d ∈ J, price (pick m n) (i+1-d)^2 * energy (detail i j (W z hk (headDensity D H A d))) := by
  intro hk
  have hc (d : ℕ) (hd' : d ∈ J) := And.intro (hd d hd').1 ((hd d hd').2.trans hm)
  have h7 := h.trans hm
  have hD := hj.trans hn
  rw [lift_energy z h7 hi hD (refHead_proj hD (fun _ hu => ((hc _ (ha _ hu)).2.trans hi)))]
  have hs := Wseven.group_energy h7 hi (high z (h7.trans hi))
    (proj_of_lift _ (rootWeight z)) hA ha hc (fun d => refDensity (j-d))
    (fun d => price (pick m n) (i+1-d)) (fun _ _ => positive _ _) hq (hp i j hm hi hj)
  refine hs.trans (le_of_eq (congrArg (Q * ·) (sum_congr rfl fun d _ => ?_)))
  rw [lift_energy z h7 hi hD (project_count hD A H d)]
  rfl



#print axioms consume
#print axioms Weighted.control
#print axioms portion

end

end CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest.Reweight
end
