module
public import FanRiverWideWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.River.Wide
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000


open Source (e e_pos e_nat e_add)
open Source.Contact.Secondary.Growth (first gap side next up first_identity first_props
  up_props disjoint up_inj first_inj Support rSide σ H H_pos power power_pos rises branches)

def coeff : ℝ := 1/156604
def capital (w : ℕ → ℕ → ℕ) (i y : ℕ) := coeff*w i y*power y
def wage (w : ℕ → ℕ → ℕ) (f : Frame) (y : ℕ) := capital w (label f y) y

variable {x y i : ℕ} {f : Frame} {w : ℕ → ℕ → ℕ}

theorem coeff_pos : 0 < coeff := by norm_num [coeff]
theorem wage_nn (w : ℕ → ℕ → ℕ) (f : Frame) (y : ℕ) : 0 ≤ wage w f y :=
  mul_nonneg (mul_nonneg coeff_pos.le (Nat.cast_nonneg _)) (power_pos _).le

theorem balance_at (hs : Support w) (hi : i ≤ 13) (hn : ¬ Stop f y) :
    capital w i y ≤ capital w (next i) (up y) +
      (if Take f i y then capital w (side i y) (first y) else 0) := by
  have hu := mul_le_mul_of_nonneg_left (rises y)
    (mul_nonneg coeff_pos.le (Nat.cast_nonneg (α:=ℝ) (w (next i) (up y))))
  have h := hs.row i y hi
  have hc : 0 ≤ coeff*power y := mul_nonneg coeff_pos.le (power_pos _).le
  unfold capital
  by_cases ht : y%3≠0 ∧ 0 < i
  · have ha : Take f i y := ⟨lt_of_not_ge (fun hh => hn ⟨hh,ht.1⟩),ht⟩
    rw [ite_eq_left ht] at h
    rw [ite_eq_left ha]
    have h₁ : (268435456:ℝ)*w i y ≤
        76501058*w (next i) (up y) + (rSide y:ℝ)*w (side i y) (first y) := by
      exact_mod_cast h
    have hv := mul_le_mul_of_nonneg_left (branches ht.1)
      (mul_nonneg coeff_pos.le (Nat.cast_nonneg (α:=ℝ) (w (side i y) (first y))))
    linarith only [hu,hv,mul_le_mul_of_nonneg_left h₁ hc]
  · have ha : ¬ Take f i y := fun he => ht he.2
    rw [ite_eq_right ht,add_zero] at h
    rw [ite_eq_right ha,add_zero]
    have h₁ : (268435456:ℝ)*w i y ≤ 76501058*w (next i) (up y) := by exact_mod_cast h
    linarith only [hu,mul_le_mul_of_nonneg_left h₁ hc]


theorem initial_value (s : Support w) (h : x ∈ f.roots) :
    (x:ℝ)^(-σ) ≤ wage w f (first x) := by
  rw [wage,(Walk.start (f:=f) h).label_eq]
  have r := f.root _ h
  have hx : 0<(x:ℝ) := by exact_mod_cast r.odd.pos
  have hh : H (first x) ≤ x := by
    have he : 3*(first x:ℝ)+1=2^gap x*x := by exact_mod_cast first_identity r.unit
    unfold H
    rw [he,div_le_iff₀ (by norm_num : (0:ℝ)<4),mul_comm (x:ℝ)]
    exact mul_le_mul_of_nonneg_right (by unfold gap;split <;> norm_num) hx.le
  have hp : (x:ℝ)^(-σ) ≤ power (first x) :=
    Real.rpow_le_rpow_of_nonpos (H_pos _) hh (by norm_num [σ])
  have hw : 1 ≤ coeff*w 0 (first x) := by
    rw [coeff,div_mul_eq_mul_div,le_div_iff₀ (by norm_num),one_mul,one_mul]
    exact_mod_cast s.low (first x)
  exact hp.trans (le_mul_of_one_le_left (power_pos _).le hw)

/-- The support ranges over at most a factor 2^10. The affine
coordinate (3y+1)/4 ≥ y/2 costs at most one additional bit. -/
theorem terminal (s : Support w) (h : Walk f i y) (hs : Stop f y) :
    capital w i y ≤ e (11 - σ*f.T) := by
  have hy : 0 < (y:ℝ) := by exact_mod_cast h.odd.pos
  have he : coeff*w i y ≤ 2^10 := by
    have hf : (w i y:ℝ) ≤ 156604*2^10 := by
      exact_mod_cast (s.high i y h.cap).trans (by decide : 134217727≤156604*2^10)
    refine (mul_le_mul_of_nonneg_left hf coeff_pos.le).trans_eq ?_
    unfold coeff
    ring
  have hv : power y ≤ 2*(y:ℝ)^(-σ) := by
    have hh : (y:ℝ)/2 ≤ H y := by unfold H;linarith only [hy]
    refine le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) hh
      (by norm_num [σ] : -σ≤0)) ?_
    rw [Real.div_rpow hy.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
      div_inv_eq_mul,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤2) (by norm_num [σ] : σ≤1)).trans_eq (Real.rpow_one _)
  have hm : (y:ℝ)^(-σ) ≤ ((2:ℝ)^f.T)^(-σ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hs.1) (by norm_num [σ])
  refine (mul_le_mul he (hv.trans (mul_le_mul_of_nonneg_left hm (by norm_num)))
    (power_pos _).le (by positivity)).trans_eq ?_
  have id : ((2:ℝ)^f.T)^(-σ) = e (-(σ*f.T)) := by
    rw [← e_nat,e,e,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  rw [id,sub_eq_add_neg,e_add,show e 11=(2:ℝ)^11 from e_nat 11]
  ring

theorem live_value (s : Support w) (hy : y ∈ live f) :
    wage w f y ≤ wage w f (up y) +
      (if Take f (label f y) y then wage w f (first y) else 0) := by
  have h := live_walk hy
  have hn := (mem_filter.mp hy).2
  have hu := balance_at s h.cap hn
  unfold wage
  rw [(Walk.rise h hn).label_eq]
  by_cases ha : Take f (label f y) y
  · rw [ite_eq_left ha,(Walk.branch h ha).label_eq]
    rwa [ite_eq_left ha] at hu
  · rw [ite_eq_right ha]
    rwa [ite_eq_right ha] at hu

theorem direct_image (f : Frame) : Set.InjOn first f.roots := by
  intro x hx y hy
  have a := f.root _ hx
  have b := f.root _ hy
  exact first_inj a.odd a.unit b.odd b.unit

theorem side_image (f : Frame) : Set.InjOn first (branch f) := by
  intro x hx y hy
  exact first_inj (branch_walk hx).odd (mem_filter.mp hx).2.2.1
    (branch_walk hy).odd (mem_filter.mp hy).2.2.1

theorem separated (f : Frame) :
    Disjoint (f.roots.image first) ((live f).image up ∪ (branch f).image first) ∧
    Disjoint ((live f).image up) ((branch f).image first) := by
  constructor
  · refine disjoint_left.mpr ?_
    intro z hz hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hr := f.root _ hx
    rcases mem_union.mp hu with h|h
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact disjoint hr.odd hr.unit (live_walk hy).odd he.symm
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      have ha := first_inj (branch_walk hy).odd (mem_filter.mp hy).2.2.1 hr.odd hr.unit he
      subst y
      exact (branch_walk hy).blocked hx
  · refine disjoint_left.mpr ?_
    intro z hu hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,he⟩ := mem_image.mp hv
    exact disjoint (branch_walk hy).odd (mem_filter.mp hy).2.2.1 (live_walk hx).odd he

theorem included (f : Frame) :
    f.roots.image first ∪ ((live f).image up ∪ (branch f).image first) ⊆ tree f := by
  intro z hz
  rcases mem_union.mp hz with hr|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (Walk.start (f:=f) hx).mem
  rcases mem_union.mp h with hu|hv
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact (Walk.rise (live_walk hy) (mem_filter.mp hy).2).mem
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact (Walk.branch (branch_walk hy) (mem_filter.mp hy).2).mem


/-- Sum the local inequalities over the finite forest. Interior wages
cancel exactly because the three incoming images are disjoint. -/
theorem support_mass (s : Support w) (f : Frame) :
    (∑ x ∈ f.roots, (x:ℝ)^(-σ)) ≤ (leaves f).card * e (11 - σ*f.T) := by
  have h := sum_le_sum_of_subset_of_nonneg (included f) (f:=wage w f)
    (fun y _ _ => wage_nn _ _ _)
  rw [sum_union (separated f).1,sum_union (separated f).2,
    sum_image (direct_image f),sum_image up_inj.injOn,sum_image (side_image f)] at h
  have h₁ := sum_le_sum (s:=f.roots) fun _ hx => initial_value (f:=f) s hx
  have h₂ := sum_le_sum (s:=live f) fun _ hy => live_value (f:=f) s hy
  rw [sum_add_distrib,← sum_filter] at h₂
  have ht : (∑ y ∈ leaves f, wage w f y)+(∑ y ∈ live f, wage w f y) =
      ∑ y ∈ tree f, wage w f y := sum_filter_add_sum_filter_not _ _ _
  have hh : ∑ y ∈ leaves f, wage w f y ≤ ∑ _y ∈ leaves f, e (11 - σ*f.T) :=
    sum_le_sum fun _ hy => terminal s (mem_tree (mem_filter.mp hy).1) (mem_filter.mp hy).2
  rw [sum_const,nsmul_eq_mul] at hh
  unfold branch at h
  linarith only [h,h₁,h₂,ht,hh]

/-- Arbitrary handoff set in [2^X,2^T). Each forward prefix before
low contact contains no other handoff. We impose no condition on the
orbit after that contact except the short low-age bound. -/
theorem grow_of_support {roots : Finset ℕ} {X T M W : ℕ}
    (support : ∃ w, Support w)
    (hX : 40 ≤ X) (hT : X < T) (hW : 241*(T-X+6) ≤ 100*W)
    (hr : ∀ x ∈ roots, Odd x ∧ x%3 ≠ 0 ∧ 2^X ≤ x ∧ x < 2^T ∧
      ∃ n ≤ M+1, collatzAccel^[n] x < 3^23 ∧
        ∀ i, 0 < i → i < n → collatzAccel^[i] x ∉ roots)
    (small : ∀ z : ℕ, Odd z → z < 3^23 → ∃ i ≤ 2529, collatzAccel^[i] z = 1) :
    ∃ S : Finset ℕ, (∀ y ∈ S, 2^T ≤ y ∧ y < 2^(T+4) ∧ Odd y ∧ y%3 ≠ 0 ∧
      ∃ i ≤ 2530+M+W, collatzAccel^[i] y = 1) ∧
      (∑ x ∈ roots, (x:ℝ)^(-(115/127:ℝ))) ≤ S.card * e (11 - (115/127:ℝ)*T) := by
  let f : Frame := ⟨X,T,M,W,roots,hX,hT,hW,fun x hx => by
    obtain ⟨o,u,lo,hi,r⟩ := hr x hx
    exact ⟨o,u,lo,hi,r⟩⟩
  obtain ⟨w,s⟩ := support
  refine ⟨leaves f,?_,support_mass s f⟩
  intro y hy
  obtain ⟨hm,hs⟩ := mem_filter.mp hy
  have a := mem_tree hm
  refine ⟨hs.1,?_,a.odd,hs.2,a.age small⟩
  rw [pow_add,Nat.mul_comm]
  exact a.size.1

#print axioms support_mass
#print axioms grow_of_support

end
end CollatzLocal.Narrow.DensityRoute.Port.River.Wide
end
