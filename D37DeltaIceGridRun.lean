module
public import D37DeltaQuadCompare
public import D37DeltaIceGridCheck
public import D37DeltaIcePentaMove
public import D37DeltaNovAngle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Interpret every numerical row, including rows below the starting
widths of the analytic asymptotic formulas. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Grid5
open Real

set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

variable {v d a m t k : ℕ} {f : ℕ → ℕ}

private theorem spos : 0 < (scale : ℝ) := by norm_num [scale]

private theorem bottom (hm : m ≤ 960) (h : t^2*(m+9) ≤ (2*k*scale)^2) :
    Radius m k (t/(scale:ℝ)) := by
  have hl : ((m:ℝ)+1) ≤ Real.exp 7 := by
    have he : Real.exp 7 = Real.exp 1 ^ (7:ℕ) := by rw [← Real.exp_nat_mul];norm_num
    rw [he]
    have hm' : (m:ℝ) ≤ 960 := by exact_mod_cast hm
    refine le_trans (b:=(27/10:ℝ)^7) (by linarith only [hm']) ?_
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  have hd : NovAngle.Binary.den m ≤ (m:ℝ)+9 := by
    unfold NovAngle.Binary.den
    linarith only [(Real.log_le_iff_le_exp (by positivity : (0:ℝ)<m+1)).mpr hl]
  have hh : (t:ℝ)^2*((m:ℝ)+9) ≤ (2*k*(scale:ℝ))^2 := by exact_mod_cast h
  have hx := (mul_le_mul_of_nonneg_left hd (sq_nonneg (t:ℝ))).trans hh
  have hp := NovAngle.Binary.pos m
  have hs := spos
  refine thin ?_ (NovAngle.Binary.radius m k)
  apply (sq_le_sq₀ (by positivity) (mul_nonneg (Nat.cast_nonneg _) (NovAngle.Binary.apos _).le)).mp
  rw [mul_pow,NovAngle.Binary.square]
  field_simp
  linarith only [hx]

private theorem curvature (hd : 0 < d) (h : price v t d a) :
    ((t:ℝ)/d)^2 ≤ 1-((v:ℝ)/100000)*((a:ℝ)/scale)^2 := by
  have hs := spos
  unfold price at h
  have hp : 100000*(t:ℝ)^2*scale^2 + (v:ℝ)*d^2*a^2 ≤ 100000*(d:ℝ)^2*scale^2 := by
    exact_mod_cast h
  field_simp
  linarith only [hp]

private theorem carries {j : ℕ} (h : ready f m k d a) (hj : j ≤ 3) : fit f m k d a j := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem child {j : ℕ} (h : fit f m k d a j)
    (hs : Radius m (k-j) ((get f m (k-j):ℝ)/scale)) :
    Radius m (k-j) ((d:ℝ)/scale - j*((a:ℝ)/scale)) := by
  unfold fit at h
  have hc : (d:ℝ) ≤ get f m (k-j) + j*(a:ℝ) := by exact_mod_cast h
  have hp := spos
  refine thin ?_ hs
  field_simp
  linarith only [hc]

private theorem run (five : Penta.Small (786/1000)) {f : ℕ → ℕ} (check : Lite.pack (test f) 0 26908 = true)
    (hm : m ≤ 960) (hk : k ≤ 27) :
    Radius m k ((get f m k:ℝ)/scale) := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    let z := f (28*m+k)
    let d := (z >>> 32) % 4294967296
    let a := (z >>> 64) % 4294967296
    let t := get f m k
    have he := Lite.in_pack check (Nat.zero_le (28*m+k)) (by omega)
    unfold test at he
    dsimp only at he
    rw [show (28*m+k)/28=m by omega,show (28*m+k)%28=k by omega] at he
    let b := z >>> 96
    by_cases hzero : b = 0
    · rw [ite_eq_left hzero,decide_eq_true_eq] at he
      exact bottom hm he
    rw [ite_eq_right hzero] at he
    by_cases hfull : b = 2
    · rw [ite_eq_left hfull,decide_eq_true_eq] at he
      exact Penta.full he
    rw [ite_eq_right hfull,Bool.and_eq_true,decide_eq_true_eq] at he
    have ht : 0 < t := he.1.1
    have ha : 0 < a := he.1.2.1
    have hp := spos
    have hd' : 0 < d := he.1.2.2
    have ee : (t:ℝ)/scale = t/(d:ℝ)*(d/scale) := by field_simp
    change Radius m k ((t:ℝ)/scale)
    have hg := he.2
    by_cases h1 : b = 1
    · rw [ite_eq_left h1,decide_eq_true_eq] at hg
      obtain ⟨hm',hk',hc,hs,hmk⟩ := hg
      have e := curvature hd' hc
      have hs' := child hs (ih _ (by omega) (by omega) (by omega))
      have hmk' := child hmk (ih _ (by omega) (by omega) (by omega))
      simp only [Nat.sub_zero,Nat.cast_zero,zero_mul,sub_zero] at hs'
      simp only [Nat.cast_one,one_mul] at hmk'
      have hp' : ((t:ℝ)/scale)^2 ≤ ((d:ℝ)/scale)^2*(1-((a:ℝ)/scale)^2/4) := by
        rw [ee,mul_pow]
        refine le_trans (mul_le_mul_of_nonneg_right e (sq_nonneg ((d:ℝ)/scale))) ?_
        change (1 - ((25000:ℕ):ℝ) / 100000 * ((a:ℝ)/scale)^2) * ((d:ℝ)/scale)^2 ≤ _
        apply le_of_eq
        push_cast
        ring
      have step := Penta.one (m:=m-1) (k:=k) (a:=(a:ℝ)/scale) (d:=(d:ℝ)/scale)
        (t:=(t:ℝ)/scale) hk' (by positivity) (by positivity) (by positivity) hp' hs' hmk'
      rwa [Nat.sub_add_cancel hm'] at step
    rw [ite_eq_right h1] at hg
    rw [ee]
    by_cases h3 : b = 3
    · rw [ite_eq_left h3,decide_eq_true_eq] at hg
      obtain ⟨hm',hk',hb,hc,hs,ha'⟩ := hg
      have hs₂ : 10*(a:ℝ)^2 ≤ (scale:ℝ)^2 := by exact_mod_cast (show 10*a^2 ≤ scale^2 from ha')
      have hda : 3*(d:ℝ)*a ≤ 2*(scale:ℝ)^2 := by exact_mod_cast (show 3*d*a ≤ 2*scale^2 from hb)
      have e := curvature hd' hc
      rw [show (60000:ℕ)/(100000:ℝ)=0.60 by norm_num] at e
      have step := Oct.lift (m:=m-3) (k:=k) (a:=(a:ℝ)/scale) Oct.cmp60 hk'
        (by positivity) (by field_simp;linarith only [hs₂])
        (by positivity : 0 ≤ (d:ℝ)/scale) (by field_simp;linarith only [hda])
        (by positivity : 0 < (t:ℝ)/d) e
        (fun j hj => child (carries hs hj) (ih _ (by omega) (by omega) (by omega)))
      rwa [Nat.sub_add_cancel hm'] at step
    rw [ite_eq_right h3] at hg
    split at hg
    · rw [decide_eq_true_eq] at hg
      obtain ⟨hm',hk',hb,hc,he',hs,hs'⟩ := hg
      have ha₁ : 4*(a:ℝ) < d := by exact_mod_cast (show 4*a < d from hb)
      have hda : 100*(d:ℝ)*a ≤ 39*(scale:ℝ)^2 := by exact_mod_cast (show 100*d*a ≤ 39*scale^2 from hc)
      have pass (j) (hj : j ≤ 4) : fit f (m-4) k d a j := by
        by_cases h : j = 4
        · exact h.symm ▸ hs'
        exact carries hs (by omega)
      have e := curvature hd' he'
      rw [show ((68075:ℕ):ℝ) = (68075:ℝ) by norm_num] at e
      have step := Quad.lift (m:=m-4) (k:=k) (a:=(a:ℝ)/scale) Quad.four hk'
        (by positivity) (by field_simp;linarith only [ha₁] : 4*((a:ℝ)/scale) < (d:ℝ)/scale)
        (by field_simp;linarith only [hda])
        (by positivity : 0 < (t:ℝ)/d) e
        (fun j hj => child (pass j hj) (ih _ (by omega) (by omega) (by omega)))
      rwa [Nat.sub_add_cancel hm'] at step

    · rw [decide_eq_true_eq] at hg
      obtain ⟨hm',hk',hb,hc,he',hs,hs4,hs5⟩ := hg
      have ha₁ : 5*(a:ℝ) < d := by exact_mod_cast (show 5*a < d from hb)
      have hda : 100*(d:ℝ)*a ≤ 22*(scale:ℝ)^2 := by exact_mod_cast (show 100*d*a ≤ 22*scale^2 from hc)
      have pass (j) (hj : j ≤ 5) : fit f (m-5) k d a j := by
        by_cases h : j = 5
        · exact h.symm ▸ hs5
        by_cases h : j = 4
        · exact h.symm ▸ hs4
        exact carries hs (by omega)
      have e := curvature hd' he'
      rw [show (78600:ℕ)/(100000:ℝ) = 786/1000 by norm_num] at e
      have step := Penta.lift (m:=m-5) (k:=k) (a:=(a:ℝ)/scale) five hk'
        (by positivity) (by field_simp;linarith only [ha₁] : 5*((a:ℝ)/scale) < (d:ℝ)/scale)
        (by field_simp;linarith only [hda])
        (by positivity : 0 < (t:ℝ)/d) e
        (fun j hj => child (pass j hj) (ih _ (by omega) (by omega) (by omega)))
      rwa [Nat.sub_add_cancel hm'] at step

theorem sound_of (five : Penta.Small (786/1000)) {z : ℕ} (h : Lite.pack (test f) 0 26908 = true) (hm : m ≤ 960) (hk : k ≤ 27)
    (he : scale*z ≤ 512*get f m k) : Radius m k ((z:ℝ)/512) := by
  have hg : (scale:ℝ)*z ≤ 512*(get f m k:ℝ) := by exact_mod_cast he
  have hp := spos
  refine thin ?_ (run five h hm hk)
  field_simp
  linarith only [hg]

#print axioms sound_of
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Grid5
end
end
