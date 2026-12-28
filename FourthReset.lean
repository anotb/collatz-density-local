module

public import Level.Five.GateNarrowFourthTime
public import Level.Five.GateNarrowLateWindow
public import Level.Five.GateNarrowLate
import all Level.Five.GateNarrowLate
import Level.Five.ParentPair

/-!
# A single finite reset for the 1959 clock

The four previously checked dates can be retained. At the last one
use the tighter central interval [-1956,238424]. Its projected
contribution is at least one quarter of its mass. The exact summable
charge from the existing late comparison is below 0.000746.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

attribute [local irreducible] Active.central

variable {t N H U : ℕ} {L : ℝ} {W : Finset BWord}

noncomputable def strip (T : ℕ) : Finset BWord :=
  Active.central 38539885 249882688 T

def StripMass (t : ℕ) (W : Finset BWord) : Prop :=
  0.003 ≤ 3 * 2 ^ 65 * ∑ u ∈ W, ∑ v ∈ strip u.length, rawTerm t (u ++ v)

attribute [local irreducible] strip

theorem strip_mem {T : ℕ} {v : BWord} (h : v ∈ strip T) :
    ones v = 38539885 ∧ v.getLast? = some true ∧
      2 * 249848476 ≤ T + v.length + 1957 ∧ T + v.length ≤ 2 * 249848476 + 238424 := by
  rw [strip, Active.mem_central] at h
  exact ⟨h.1, h.2.1, by omega, by omega⟩

private theorem seed_dates (hl : 149999998 ≤ L) (hH : L + 1957 ≤ clockGamma * (H : ℝ)) :
    249848476 < H := by
  have hs : (249848476 : ℝ) < H := by
    linarith only [hl, hH,
      mul_le_mul_of_nonneg_right clockGamma_bounds.2.le (Nat.cast_nonneg H)]
  exact_mod_cast hs

private theorem strip_clocks {A : Finset BWord} {T : ℕ} (hl : 149999998 ≤ L)
    (hH : L + 1957 ≤ clockGamma * (H : ℝ)) (ht : T ≤ 2 * 211308591 + 1172892)
    (hw : ∀ v ∈ A, ones v = 38539885 ∧ v.getLast? = some true ∧
      2 * 249848476 ≤ T + v.length + 1957 ∧ T + v.length ≤ 2 * 249848476 + 238424) :
    let ℓ := L - (T : ℝ) + L3 * 211308591
    0 ≤ ℓ ∧ ∀ v ∈ A, ones v = 38539885 ∧ v.getLast? = some true ∧
      v.length < lateB ℓ 38539885 ∧
      lateB ℓ (H - 211308591) ≤ v.length + 2 * (H - 211308591 - 38539885) := by
  have hgt := seed_dates hl hH
  have hg := clockGamma_bounds.2
  rw [clockGamma] at hg hH
  have ht' : (T : ℝ) ≤ 2 * 211308591 + 1172892 := by exact_mod_cast ht
  refine ⟨by linarith only [ht', hg, hl], ?_⟩
  intro v hv
  obtain ⟨ho, he, ha, hb⟩ := hw v hv
  refine ⟨ho, he, Nat.lt_ceil.mpr ?_, Nat.ceil_le.mpr ?_⟩
  · have hb' : (T : ℝ) + v.length ≤ 2 * 249848476 + 238424 := by exact_mod_cast hb
    push_cast
    linarith only [hl, hg, hb']
  have ha' : (2 : ℝ) * 249848476 ≤ T + (v.length : ℝ) + 1957 := by exact_mod_cast ha
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 38539885 ≤ H - 211308591),
    Nat.cast_sub (by omega : 211308591 ≤ H)]
  push_cast
  linarith only [ha', hH]

private theorem strip_word {A : Finset BWord} {u : BWord} (hl : 149999998 ≤ L)
    (hH : L + 1957 ≤ clockGamma * (H : ℝ)) (hU : H ≤ U)
    (hu : u.length ≤ 2 * 211308591 + 1172892)
    (hw : ∀ v ∈ A, ones v = 38539885 ∧ v.getLast? = some true ∧
      2 * 249848476 ≤ u.length + v.length + 1957 ∧
      u.length + v.length ≤ 2 * 249848476 + 238424) :
    1 / 4 * (∑ v ∈ A, rawTerm t (u ++ v)) ≤
      rawTerm t u * proj 38539885 (groupMass U
        (lateVisits (L - (u.length : ℝ) + L3 * 211308591) 38539885 (H - 211308591)))
        ((bsrc u t).num : ResidueGroup U) := by
  obtain ⟨hℓ, hA⟩ := strip_clocks hl hH hu hw
  have hgt := seed_dates hl hH
  have hD : ∀ v ∈ A, ones v ≤ U := by
    intro v hv
    rw [(hA v hv).1]
    omega
  rw [← weigh_word t u hD, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (rawTerm_nonneg _ _)
  exact late_seed_lift hℓ (by omega) ((Nat.sub_le _ _).trans hU) hA _

private theorem strip_lower (hi : LateInput t W) (hs : StripMass t W)
    (hl : 149999998 ≤ L) (hH : L + 1957 ≤ clockGamma * (H : ℝ)) (hU : H ≤ U) :
    0.00075 ≤ 3 * 2 ^ 65 * ∑ u ∈ W, rawTerm t u * proj 38539885 (groupMass U
      (lateVisits (L - (u.length : ℝ) + L3 * 211308591) 38539885 (H - 211308591)))
      ((bsrc u t).num : ResidueGroup U) := by
  calc
    _ = (1 / 4 : ℝ) * 0.003 := by norm_num
    _ ≤ 1 / 4 * (3 * 2 ^ 65 * ∑ u ∈ W, ∑ v ∈ strip u.length, rawTerm t (u ++ v)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = 3 * 2 ^ 65 * ∑ u ∈ W, 1 / 4 * ∑ v ∈ strip u.length, rawTerm t (u ++ v) := by
      rw [← mul_sum, mul_left_comm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_) (by positivity)
      exact strip_word (A := strip u.length) hl hH hU
        (hi.shape u hu).2.2.2.1 (fun v hv => strip_mem (T := u.length) (v := v) hv)

private theorem room {t N k H : ℕ} (ht : 1 ≤ t) (hN : 0 < N) (hL : 0 ≤ clockLevel N t)
    (hH : clockGamma * (H : ℝ) ≤ clockLevel N t + 1958)
    (hm : 0.000004 ≤ 3 * 2 ^ 65 * lateRoom t (clockLevel N t) k H) :
    Visit 1959 120 N t := by
  refine ⟨(lateVisits (clockLevel N t) k H).filter
    (fun w => (boff w : ℝ) ≤ 1 ∧ BValid (t : ℚ) w), ?_, ?_⟩
  · rw [← lateRoom_eq]
    apply (mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 3 * 2 ^ 65)).mp
    exact le_trans (by norm_num) hm
  intro w hw
  obtain ⟨hm', ho, hv⟩ := mem_filter.mp hw
  obtain ⟨_, hh, hb, hl⟩ := mem_lateVisits.mp hm'
  have h₁ : clockLevel N t + L3 * ones w ≤ (w.length : ℝ) := by
    rw [hb]
    exact Nat.le_ceil _
  have h₂ : (w.length : ℝ) < clockLevel N t + L3 * ones w + 1 := by
    rw [hb]
    have h₃ : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)
    exact Nat.ceil_lt_add_one (add_nonneg hL (mul_nonneg h₃ (Nat.cast_nonneg _)))
  have hword : ClockWord N t w := by
    refine ⟨hv, hl, ho, ?_, ?_⟩ <;> rw [Yv, mul_comm (ones w : ℝ)] <;>
      linarith only [h₁, h₂]
  obtain ⟨hlo, hhi⟩ := hword.weights hN ht
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  refine ⟨hv, hl, ho, by linarith only [hlo, ht'], by linarith only [hhi, ht'], ?_⟩
  have hc := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) clockGamma_pos.le).trans hH
  rw [clockGamma, sub_mul] at hc
  push_cast
  linarith only [hc, h₁]


private theorem reset_horizon (hl : 149999998 ≤ L) :
    ∃ H : ℕ, L + 1957 ≤ clockGamma * (H : ℝ) ∧ clockGamma * (H : ℝ) ≤ L + 1958 := by
  let H := ⌈(L + 1957) / clockGamma⌉₊
  have ha : L + 1957 ≤ (H : ℝ) * clockGamma := (div_le_iff₀ clockGamma_pos).mp (Nat.le_ceil _)
  have hb : (H : ℝ) < (L + 1957) / clockGamma + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hl]) clockGamma_pos.le)
  have hc : ((H : ℝ) - 1) * clockGamma ≤ L + 1957 :=
    (le_div_iff₀ clockGamma_pos).mp (by linarith only [hb])
  exact ⟨H, by rwa [mul_comm], by linarith only [hc, clockGamma_bounds.2]⟩

theorem StripMass.visit (hs : StripMass t W) (ht : 1 ≤ t) (hi : LateInput t W)
    (hN : 2 ^ (150000000 : ℕ) * t ≤ N) : Visit 1959 120 N t := by
  have hL : 149999998 ≤ clockLevel N t := by
    have h := late_level_of_ratio (m := 149999998) (d := 150000000) ht hN (by decide)
    exact_mod_cast h
  clear hN
  have hN' : 0 < N := by
    by_contra! hn
    have he : N = 0 := by omega
    norm_num [he,clockLevel,Real.logb] at hL
  obtain ⟨H,hl,hu⟩ := reset_horizon hL
  let U := H + lateB (clockLevel N t) H
  have hU : H ≤ U := Nat.le_add_right _ _
  have hB : lateB (clockLevel N t) H ≤ U := Nat.le_add_left _ _
  have h := LateState.start hi
  have hstart : 0.00075 ≤ lateScale * ∑ u ∈ W, lateLive t U 0 H (clockLevel N t) u := by
    refine (strip_lower hi hs hL hl hU).trans_eq ?_
    refine congrArg (lateScale * ·) (sum_congr rfl fun u hm => ?_)
    have hd : (lateD 0 : ℝ) = 211308591 := by rw [lateD_zero]; norm_num
    rw [lateLive,lateTest,lateShift,(h.shape u hm).count,hd]
    rfl
  have hg (n : ℕ) : n ≤ lateD n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (lateD_lt n))
  have hb := late_bound_aux ht (by linarith only [hu] :
    clockGamma * (H : ℝ) ≤ clockLevel N t + 70499) hU hB H h
    ((show H ≤ 0+H+3 by omega).trans (hg _))
  rw [lateD_zero] at hb
  apply room (k := lateD (0+3)) ht hN' (by linarith only [hL]) hu
  change 0.000004 ≤ lateScale * _
  linarith only [hb,hstart]

#print axioms strip_mem
#print axioms StripMass.visit

end CollatzLocal.Narrow.Fourth
end


