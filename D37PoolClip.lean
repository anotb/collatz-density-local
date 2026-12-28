module
public import D37PoolDefs

/-!
# A finite count cut with a clipped complex boundary

The continuation of the clipped boundary obeys the angular estimate.
An exact Pascal identity charges each residual at its first arrival at
the count cut. Paths still below the cut at the horizon are charged
separately.
-/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal _root_.CollatzLocal.Five _root_.CollatzLocal.Narrow.Slide
open _root_.CollatzLocal.Five.Residual
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 70000

namespace Clip

variable {s d J H t : ℕ} {x : ResidueGroup s} {δ : ℝ} {err : ℕ → ℝ}

/-- The last summand is precisely the mass that first reaches column k+1. -/
theorem pascal (t k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (k+1), (t.choose j:ℝ) * (f j + f (j+1))) =
    (∑ j ∈ range (k+1), ((t+1).choose j:ℝ) * f j) + (t.choose k:ℝ) * f (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [sum_range_succ _ (k+1)]
    rw [ih,Nat.choose_succ_succ,Nat.cast_add]
    ring

def inside (J : ℕ) (v : ℕ → ℕ → ℝ) (t : ℕ) :=
  (∑ j ∈ range J, (t.choose j : ℝ) * v t j) / 2^t

theorem advance {v : ℕ → ℕ → ℝ} (hj : 0 < J)
    (hv : ∀ j < J, 2 * v t j ≤ v (t+1) j + v (t+1) (j+1))
    (he : v (t+1) J ≤ err t) :
    inside J v t ≤ inside J v (t+1) + ((t.choose (J-1):ℝ)/2^(t+1))*err t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold inside
  rw [div_mul_eq_mul_div,← add_div,pow_succ',← mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range (k+1), (t.choose j:ℝ)*(v (t+1) j + v (t+1) (j+1)) := by
      refine sum_le_sum fun j hj' => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hv j (mem_range.mp hj')) (by positivity)
    _ ≤ _ := by
      rw [pascal]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))

/-- An arbitrary finite horizon, with a uniform bound on the surviving paths. -/
theorem telescope {v : ℕ → ℕ → ℝ} {R : ℝ} (hj : 0 < J)
    (hv : ∀ t < H, ∀ j < J, 2 * v t j ≤ v (t+1) j + v (t+1) (j+1))
    (he : ∀ t < H, v (t+1) J ≤ err t)
    (hr : ∀ j < J, v H j ≤ R) :
    v 0 0 ≤ (∑ t ∈ range H, ((t.choose (J-1):ℝ)/2^(t+1))*err t) +
        R * (∑ j ∈ range J, (H.choose j:ℝ)/2^H) := by
  let hit := fun t : ℕ => ((t.choose (J-1):ℝ)/2^(t+1))*err t
  have walk (n : ℕ) (hn : n ≤ H) :
      v 0 0 ≤ (∑ t ∈ range n, hit t) + inside J v n := by
    induction n with
    | zero =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [inside,sum_range_succ' _ k]
      simp
    | succ n ih =>
      refine (ih (by omega)).trans ?_
      rw [sum_range_succ,add_assoc,add_comm (hit n)]
      exact add_le_add le_rfl (advance hj (hv n hn) (he n hn))
  refine (walk H le_rfl).trans (add_le_add le_rfl ?_)
  rw [inside,Finset.sum_div,mul_sum]
  refine sum_le_sum fun j hj' => ?_
  rw [← div_mul_eq_mul_div,mul_comm R]
  exact mul_le_mul_of_nonneg_left (hr j (mem_range.mp hj')) (by positivity)

/-- A complex unit disk value, rescaled by δ when used at the cut. -/
def disk (δ : ℝ) (z : ℂ) := z / ((max δ ‖z‖ : ℝ) : ℂ)

theorem disk_le (hδ : 0 < δ) (z : ℂ) : ‖disk δ z‖ ≤ 1 := by
  have hp := hδ.trans_le (le_max_left δ ‖z‖)
  rw [disk,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact le_max_right _ _

theorem excess {e : ℝ} {z : ℂ} (hδ : 0 < δ) (he : 0 ≤ e) (hz : ‖z‖ ≤ δ+e) :
    ‖z - (δ:ℂ) * disk δ z‖ ≤ e := by
  let r := max δ ‖z‖
  have hr : δ ≤ r := le_max_left _ _
  have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hδ.trans_le hr).ne'
  have eq : z - (δ:ℂ) * disk δ z = ((r-δ : ℝ) : ℂ) * disk δ z := by
    rw [Complex.ofReal_sub,sub_mul]
    have hm : (r:ℂ) * disk δ z = z := mul_div_cancel₀ _ hn
    rw [hm]
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr)]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr hr) (disk_le hδ z)).trans
    (sub_le_iff_le_add'.mpr (max_le (le_add_of_nonneg_right he) hz))

/-- The remaining number of dates is the recursion parameter. -/
def extend (x : ResidueGroup s) (J : ℕ) (B : ℕ → ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0, t, j => if j = J then B t else 0
  | n+1, t, j => if j = J then B t else
      (extend x J B n (t+1) j + turn x t j * extend x J B n (t+1) (j+1))/2

theorem extend_le (x : ResidueGroup s) (J : ℕ) {B : ℕ → ℂ}
    (hb : ∀ t, ‖B t‖ ≤ 1) (n t j : ℕ) : ‖extend x J B n t j‖ ≤ 1 := by
  induction n generalizing t j with
  | zero =>
    rw [extend]
    split
    · exact hb _
    simp
  | succ n ih =>
    rw [extend]
    split
    · exact hb _
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,turn,fxChar_norm_eq_one,one_mul]
    linarith only [ih (t+1) j,ih (t+1) (j+1)]

theorem continuation (x : ResidueGroup s) (H : ℕ) (hj : s ≤ J)
    {B : ℕ → ℂ} (hb : ∀ t, ‖B t‖ ≤ 1) :
    ∃ G, Frame x (J-s) H G ∧ (∀ t, H < t → ∀ j, G t j = 0) ∧
      (∀ t ≤ H, G t J = B t) ∧ (∀ j < J, G H j = 0) := by
  let G := fun t j => if t ≤ H then extend x J B (H-t) t j else 0
  have hz (t : ℕ) (ht : H < t) (j : ℕ) : G t j = 0 := ite_eq_right (not_le.mpr ht)
  have hend (j : ℕ) (h : j < J) : G H j = 0 := by
    rw [show G H j = extend x J B (H-H) H j from ite_eq_left le_rfl,
      Nat.sub_self,extend,ite_eq_right h.ne]
  have htop (t : ℕ) (ht : t ≤ H) : G t J = B t := by
    rw [show G t J = extend x J B (H-t) t J from ite_eq_left ht]
    cases H-t <;> simp [extend]
  refine ⟨G,⟨?_,?_,?_⟩,hz,htop,hend⟩
  · intro t j h
    rcases lt_or_ge t H with ht|ht
    · have he : t+1 ≤ H := ht
      simp only [G,ite_eq_left ht.le,ite_eq_left he]
      rw [show H-t = H-(t+1)+1 by omega,extend,ite_eq_right (by omega : j ≠ J)]
      ring
    have h0 : G t j = 0 := by
      rcases ht.eq_or_lt with rfl|h'
      · exact hend _ (by omega)
      exact hz _ h' _
    rw [h0,hz (t+1) (by omega),hz (t+1) (by omega),mul_zero,mul_zero,add_zero]
  · intro t j _
    unfold G
    split
    · exact extend_le x J hb _ _ _
    simp
  intro t ht j _
  rw [hz t ht j,norm_zero]
  exact (steep_pos _).le

def Steps (x : ResidueGroup s) (J : ℕ) (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ t j, j < J → 2 * F t j = F (t+1) j + turn x t j * F (t+1) (j+1)

variable {F G : ℕ → ℕ → ℂ}

theorem Steps.sub (hf : Steps x J F) (hg : Steps x J G) (a : ℂ) :
    Steps x J (fun t j => F t j - a * G t j) := by
  intro t j hj
  dsimp only
  rw [mul_sub,hf t j hj,mul_left_comm (2:ℂ) a,hg t j hj]
  ring

theorem Steps.half (hf : Steps x J F) (t j : ℕ) (hj : j < J) :
    2 * ‖F t j‖ ≤ ‖F (t+1) j‖ + ‖F (t+1) (j+1)‖ := by
  have hh := norm_add_le (F (t+1) j) (turn x t j * F (t+1) (j+1))
  rwa [← hf t j hj,norm_mul,Complex.norm_ofNat,norm_mul,
    turn,fxChar_norm_eq_one,one_mul] at hh

theorem residual (hj : s+62 ≤ J) (hδ : 0 < δ) (hf : Steps x J F)
    (hb : ∀ j < J, ‖F 400 j‖ ≤ 2) (herr : ∀ t < 400, 0 ≤ err t)
    (he : ∀ t < 400, ‖F (t+1) J‖ ≤ δ + err t) :
    ∃ G, Frame x (J-s) 400 G ∧ (∀ t, 400 < t → ∀ j, G t j = 0) ∧
      ‖F 0 0 - (δ:ℂ)*G 0 0‖ ≤ stopped J err := by
  obtain ⟨G,hG,hz,htop,hend⟩ := continuation x 400 (by omega : s ≤ J)
    (fun t => disk_le hδ (F t J))
  have hg : Steps x J G := fun t j h => hG.step t j (by omega)
  have hv := hf.sub hg (δ:ℂ)
  refine ⟨G,hG,hz,telescope (v:=fun t j => ‖F t j - (δ:ℂ)*G t j‖)
    (H:=400) (J:=J) (err:=err) (R:=2) (by omega) (fun t _ => hv.half t) ?_ ?_⟩
  · intro t ht
    rw [htop (t+1) ht]
    exact excess hδ (herr t ht) (he t ht)
  intro j h
  rw [hend j h,mul_zero,sub_zero]
  exact hb j h

theorem width (hj : s+62 ≤ J) : Width 80 (J-s) := by
  refine ⟨by decide,?_⟩
  exact (by decide +kernel : (3:ℕ)^80 * 2^15 < 2^(80+62)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem split_norm (z w : ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ‖z‖ ≤ c * ‖w‖ + ‖z - (c:ℂ)*w‖ := by
  have h := norm_add_le ((c:ℂ)*w) (z - (c:ℂ)*w)
  rwa [show (c:ℂ)*w + (z - (c:ℂ)*w) = z by ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] at h

theorem last (x : ResidueGroup s) (t : ℕ) (h : s ≤ J) : Narrow.future 1 x t J = 1 := by
  rw [Narrow.future_after _ _ _ _ h,show after 1 = 1 by norm_num [after],one_pow,one_pow,one_mul]

theorem reference (x : ResidueGroup s) (t j : ℕ) : ‖Narrow.future 1 x t j‖ ≤ 1 := by
  rcases le_total j s with h|h
  · rw [Narrow.future_before _ _ _ _ h,one_pow,one_mul]
    exact clock_unit (by simp) _ _
  rw [last x t h,norm_one]

end Clip

theorem clipping {s d J : ℕ} {x : ResidueGroup s} {F : ℕ → ℕ → ℂ}
    {c δ : ℝ} {err : ℕ → ℝ}
    (hc : ArcCover) (hx : IsUnit x) (hd : d ≤ s) (hs : s ≤ 80) (hj : s + 62 ≤ J)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hδ : 0 < δ)
    (hr : Flow x J F) (herr : ∀ t < 400, 0 ≤ err t)
    (he : ∀ t < 400, ‖F (t+1) J - (c:ℂ)‖ ≤ δ + err t) :
    ‖F 0 0‖ ≤ c*‖refLawDft s x‖ + δ*((SlideRaw.token d:ℝ)/10^10) + stopped J err := by
  let W := fun t j => F t j - (c:ℂ) * Narrow.future 1 x t j
  have hw : Clip.Steps x J W := Clip.Steps.sub (F:=F) (G:=Narrow.future 1 x) hr.step
    (fun t j _ => Narrow.future_step (by simp) x t j) c
  have hb (j : ℕ) (h : j < J) : ‖W 400 j‖ ≤ 2 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc0]
    have hm := (mul_le_of_le_one_right hc0 (Clip.reference x 400 j)).trans hc1
    linarith only [hm,hr.bound 400 j h.le]
  have hcut (t : ℕ) (ht : t < 400) : ‖W (t+1) J‖ ≤ δ + err t := by
    unfold W
    rw [Clip.last x (t+1) (by omega : s ≤ J),mul_one]
    exact he t ht
  obtain ⟨G,hG,hz,hres⟩ := Clip.residual hj hδ hw hb herr hcut
  have hprice := (hG.window hc (Clip.width hj) hx hz).trans (scalar hd (by decide : 80 ≤ 176))
  rw [min_eq_left (hd.trans hs)] at hprice
  have hfirst : Narrow.future 1 x 0 0 = refLawDft s x := by
    rw [Narrow.future_first,Narrow.clock,← Marked.dft_one]
    simp
  have hnorm : ‖F 0 0‖ ≤ c * ‖refLawDft s x‖ + ‖W 0 0‖ := by
    rw [← hfirst]
    exact Clip.split_norm _ _ hc0
  rw [add_assoc]
  exact hnorm.trans (add_le_add le_rfl ((Clip.split_norm _ _ hδ.le).trans
    (add_le_add (mul_le_mul_of_nonneg_left hprice hδ.le) hres)))

#print axioms Clip.telescope
#print axioms Clip.continuation
#print axioms Clip.residual
#print axioms clipping
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
end
