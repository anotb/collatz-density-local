module
public import D37AnchorCut
public import D37SlideEnds
public import Level.Five.GateNarrowArcDelay
public import D37SpanPeak

/-! A window is the difference of two threshold transforms.
Both retain the same frequency even when the primitive conductor is crossed. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open Anchor
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 5000

variable {k : Fin 8} {H i Q T : ℕ}

theorem first_width : ∀ k, (Calendar.first k).high + 1 = (Calendar.first k).low + 90 :=
  by decide +kernel

theorem empty_head (Q : ℕ) (x : ResidueGroup Q) : lawFT (refHead Q ∅) x = 0 := by
  simp [lawFT,refHead,headLaw,fxDft]

theorem above_high (hh : (Calendar.first k).high < i) (H Q : ℕ) (x : ResidueGroup Q) :
    pieceEnd H i k Q x = 0 := by
  have he : endings H i k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have := (mem_filter.mp hw).2.2
    omega
  rw [pieceEnd,he,empty_head]

private theorem at_end (i : ℕ) (k : Fin 8) (x : ResidueGroup Q) :
    pieceEnd (Calendar.first k).date i k Q x =
      pulse x 0 ((Calendar.first k).low-i) - pulse x 0 ((Calendar.first k).high+1-i) := by
  have hw := first_width k
  by_cases hi : (Calendar.first k).high < i
  · rw [above_high hi,Nat.sub_eq_zero_of_le (by omega : (Calendar.first k).low ≤ i),
      Nat.sub_eq_zero_of_le hi,sub_self]
  rw [pulse_empty _ (by omega : 0 < (Calendar.first k).high+1-i),sub_zero]
  have hz : allWords 0 = {[]} := by
    ext v
    simp [mem_allWords]
  by_cases hl : (Calendar.first k).low ≤ i
  · have he : endings (Calendar.first k).date i k = {[]} := by
      simp [endings,hz,hl,le_of_not_gt hi]
    rw [pieceEnd,he,Renew.root_ref,lawFT_ref,Nat.sub_eq_zero_of_le hl,pulse_full]
  have he : endings (Calendar.first k).date i k = ∅ := by
    simp [endings,hz,hl]
  rw [pieceEnd,he,empty_head,pulse_empty _ (Nat.sub_pos_of_lt (lt_of_not_ge hl))]

private theorem pulse_one (x : ResidueGroup (Q+1)) (n d : ℕ) :
    pulse (3*x) n d = pulse (residueReduction (Nat.sub_le (Q+1) 1) x) n d := by
  rw [← pow_one (3 : ResidueGroup (Q+1))]
  exact pulse_reduce (b:=1) (q:=Q) x n d

theorem ends_pulse (h : H+T = (Calendar.first k).date)
    (hq : 1560 ≤ i+Q) (x : ResidueGroup Q) :
    pieceEnd H i k Q x =
      pulse x T ((Calendar.first k).low-i) - pulse x T ((Calendar.first k).high+1-i) := by
  induction T generalizing H i Q with
  | zero =>
    rw [Nat.add_zero] at h
    subst H
    exact at_end _ _ _
  | succ n ih =>
    cases Q with
    | zero =>
      have hf := (first_range k).2
      have hw := first_width k
      rw [above_high (by omega : (Calendar.first k).high < i),
        Nat.sub_eq_zero_of_le (by omega : (Calendar.first k).low ≤ i),
        Nat.sub_eq_zero_of_le (by omega : (Calendar.first k).high+1 ≤ i),sub_self]
    | succ q =>
      have hh : H+1+n = (Calendar.first k).date := by omega
      apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
      rw [end_step (by omega : H < (Calendar.first k).date) (Nat.succ_pos q) hq,
        ih hh hq,ih hh (by omega),mul_sub (2:ℂ),pulse_step,pulse_step,
        pulse_one,pulse_one,Nat.sub_sub,Nat.sub_sub]
      ring

theorem column_pulse {a : ℕ} (hi : i < a) (ha : a ≤ 1560) (x : Z) (hx : IsUnit x)
    (h : H ≤ (Calendar.first k).date) :
    ∃ y : ResidueGroup (a-i), IsUnit y ∧ column H a x i k =
      pulse y ((Calendar.first k).date-H) ((Calendar.first k).low-i) -
      pulse y ((Calendar.first k).date-H) ((Calendar.first k).low+90-i) := by
  let z := residueReduction (Nat.sub_le 1560 i) x
  have hz : IsUnit z := hx.map _
  have hq : 1560-i = a-i+(1560-a) := by omega
  have he (Q : ℕ) (heq : Q = a-i+(1560-a)) (z : ResidueGroup Q) (hzu : IsUnit z) :
      ∃ y : ResidueGroup (a-i), IsUnit y ∧ pieceEnd H i k Q (3^(1560-a)*z) =
        pulse y ((Calendar.first k).date-H) ((Calendar.first k).low-i) -
        pulse y ((Calendar.first k).date-H) ((Calendar.first k).low+90-i) := by
    subst Q
    refine ⟨_, hzu.map (residueReduction (Nat.le_add_right (a-i) (1560-a))), ?_⟩
    rw [ends_pulse (Nat.add_sub_of_le h) (by omega),first_width,
      pulse_reduce,pulse_reduce]
  exact he _ hq z hz

#print axioms ends_pulse
#print axioms column_pulse
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end

/-! The two complementary parts of a stopped wait use the same
unmarked transform. Their lengths are binomial probabilities. -/
@[expose] public section
namespace CollatzLocal.Narrow.Anchor
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {s d n k : ℕ} {x : ResidueGroup s} {B : ℝ}

theorem full_tail (x : ResidueGroup s) (hd : s ≤ d) (t : ℕ) : tail x d t = 1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [tail,pow_add,three_pow_self_residueGroup,zero_mul,zero_mul,origin]

theorem tail_at (x : ResidueGroup (k+d)) (t : ℕ) :
    tail x d t = refLawDft k (residueReduction (Nat.le_add_right k d) (x*2⁻¹^t)) := by
  rw [tail,refLawDft_three_pow_mul]

theorem tail_price (hx : IsUnit x)
    (hp : ∀ z : ResidueGroup (s-d), IsUnit z → ‖refLawDft (s-d) z‖ ≤ B)
    (t : ℕ) : ‖tail x d t‖ ≤ B := by
  rcases le_total s d with h|h
  · rw [full_tail x h]
    rw [Nat.sub_eq_zero_of_le h] at hp
    have hu : IsUnit (0:ResidueGroup 0) := by
      have he : (0:ResidueGroup 0) = 1 := by
        apply ZMod.val_injective
        rw [ZMod.val_zero]
        exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (ZMod.val_lt (1:ResidueGroup 0)))).symm
      rw [he]
      exact isUnit_one
    simpa only [origin] using hp _ hu
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm] at hr
  subst s
  rw [Nat.add_sub_cancel] at hp
  rw [tail_at]
  exact hp _ ((unit_shift hx t).map _)

theorem uncut (x : ResidueGroup s) (d : ℕ) : core s d x (tail x d) = refLawDft s x := by
  rcases le_total s d with h|h
  · let f : ℕ → ℝ := fun _ => 1
    have hf : ForecastTest f := fun _ => ⟨zero_le_one,le_rfl⟩
    have he : tail x d = fun t => (f t:ℂ) := by
      funext t
      simp only [full_tail x h,f,Complex.ofReal_one]
    have hw : ∀ t, waitAvg (d-s) f t = 1 := by
      intro t
      simp only [waitAvg,f,mul_one]
      exact (geometric_total _).tsum_eq
    rw [he,selectCore_wait hf h]
    simp only [hw,Complex.ofReal_one,dft_one]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm] at hr
  subst s
  rw [← delayValue_one (Nat.le_add_right r d),delayValue,Nat.add_sub_cancel_left,core]
  refine tsum_congr fun w => ?_
  simp only [term,tail_at,mul_one]

theorem cost_bound {f : ℕ → ℂ} {P : ℕ → ℝ}
    (hf : Bounded f) (hP : ForecastTest P)
    (hc : ∀ t, ‖f t‖ ≤ B * P t) (x : ResidueGroup s) (d : ℕ) :
    ‖core s d x f‖ ≤ B * waitAvg d P 0 := by
  have hh := hf.summable_norm s d x
  rw [waitAvg,← tsum_mul_left]
  apply (norm_tsum_le_tsum_norm hh).trans
  refine hh.tsum_le_tsum (fun w => ?_) ((hP.summable d 0).mul_left B)
  rw [term,norm_mul,norm_mul,AddChar.norm_apply,mul_one,norm_inv,norm_pow,
    Complex.norm_ofNat,zero_add,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hc _) (by positivity)

theorem pulse_le (h : ∀ t, ‖tail x d t‖ ≤ B) (n : ℕ) :
    ‖pulse x n d‖ ≤ B * waitAvg d (finishBy n) 0 := by
  refine cost_bound (gate_norm x n d) (finishBy_test n) (fun t => ?_) _ _
  by_cases ht : t ≤ n <;> simp [gate,finishBy,ht,h t]

theorem rest_le (h : ∀ t, ‖tail x d t‖ ≤ B) (n : ℕ) :
    ‖refLawDft s x - pulse x n d‖ ≤ B * (1-waitAvg d (finishBy n) 0) := by
  let f (t : ℕ) := tail x d t - gate x n d t
  let P (t : ℕ) := 1 - finishBy n t
  have hf : Bounded f := by
    intro t
    by_cases ht : t ≤ n <;> simp [f,gate,ht,tail,unit_norm]
  have hP : ForecastTest P := by
    intro t
    simp only [P,finishBy]
    split <;> norm_num
  have hc (t : ℕ) : ‖f t‖ ≤ B * P t := by
    by_cases ht : t ≤ n <;> simp [f,P,gate,finishBy,ht,h t]
  have hg : Bounded (tail x d) := fun _ => unit_norm _
  have he : core s d x f = refLawDft s x - pulse x n d := by
    rw [← uncut x d,pulse,core,core,core,← (hg.summable_norm s d x).of_norm.tsum_sub
      ((gate_norm x n d).summable_norm s d x).of_norm]
    exact tsum_congr fun _ => by simp only [term,f,mul_sub]
  have hw : waitAvg d P 0 = 1 - waitAvg d (finishBy n) 0 := by
    rw [← (geometric_total d).tsum_eq,waitAvg,waitAvg,← (geometric_total d).summable.tsum_sub
      ((finishBy_test n).summable d 0)]
    exact tsum_congr fun _ => by simp only [P,mul_sub,mul_one]
  rw [← he,← hw]
  exact cost_bound hf hP hc x d

#print axioms uncut
#print axioms tail_price
#print axioms pulse_le
#print axioms rest_le
end
end CollatzLocal.Narrow.Anchor
end

/-! If the tested count lies at least eighteen ones past the primitive
conductor, the full clock contraction is available. -/
@[expose] public section
namespace CollatzLocal.Narrow.Anchor
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked
open _root_.CollatzLocal.Narrow.Slide _root_.CollatzLocal.Narrow.Slide.Cut Five.Residual
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000
variable {s d n : ℕ} {x : ResidueGroup s}

def run (x : ResidueGroup s) (n d t j : ℕ) :=
  pulse (3^j*(x*2⁻¹^t)) (n-t) (d-j)

theorem live_run (x : ResidueGroup s) (n d : ℕ) : Live x n (run x n d) := by
  constructor
  · intro t j ht _
    have he : 3^j*(x*2⁻¹^t)*2⁻¹ = 3^j*(x*2⁻¹^(t+1)) := by
      rw [pow_succ,mul_assoc,mul_assoc]
    have ha : 3*(3^j*(x*2⁻¹^(t+1))) = 3^(j+1)*(x*2⁻¹^(t+1)) := by
      rw [pow_succ' (3:ResidueGroup s) j,mul_assoc]
    rw [run,run,run,show n-t = n-(t+1)+1 by omega,pulse_step,he,ha,turn,Nat.sub_sub]
  intro t j _
  exact (gate_norm _ _ _).norm_core_le_one _ _ _

theorem final_run (x : ResidueGroup s) (n : ℕ) (hd : s+18 ≤ d) :
    Final s n (run x n d) := by
  intro t j hj ht
  unfold run
  have he := pulse_le (x:=3^j*(x*2⁻¹^t)) (d:=d-j)
    (B:=1) (fun _ => unit_norm _) (n-t)
  rw [one_mul,waitAvg_finishBy] at he
  unfold slack at ht
  split at ht
  next hs =>
    rw [min_eq_left hs]
    exact he.trans (small_mass (filter_subset _ _) (fun v hv => by
      have := (mem_filter.mp hv).2
      omega) hs (by omega))
  next =>
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t),pulse_empty _ (by omega),norm_zero]
    exact (steep_pos _).le

theorem delayed_peak (hc : ArcCover) (hx : IsUnit x) (hd : s+18 ≤ d) (n : ℕ) :
    ‖pulse x n d‖ ≤ (SlideRaw.token (min s 176) : ℝ) / 10^10 := by
  have hl := live_run x n d
  have hp := hl.peak hc hx (final_run x n hd) 0
  have he := (le_min (hl.bound 0 0 (by omega)) hp).trans (scalar le_rfl le_rfl)
  simpa only [run,pow_zero,mul_one,one_mul,Nat.sub_zero] using he

#print axioms live_run
#print axioms final_run
#print axioms delayed_peak
end
end CollatzLocal.Narrow.Anchor
end

/-! A signed mark costs one application of the contraction. A cut
near either edge can instead use the smaller tail. -/
@[expose] public section
namespace CollatzLocal.Narrow.Anchor
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {s d n : ℕ} {x : ResidueGroup s} {U B M : ℝ}

def signed (x : ResidueGroup s) (n d : ℕ) := 2 * pulse x n d - refLawDft s x

theorem core_two (d : ℕ) (x : ResidueGroup s) {f g : ℕ → ℂ} (hf : Bounded f) (hg : Bounded g) :
    2 * core s d x f - core s d x g = core s d x (fun t => 2 * f t - g t) := by
  rw [core,core,core,← tsum_mul_left,
    ← ((hf.summable_norm s d x).of_norm.mul_left (2:ℂ)).tsum_sub
      (hg.summable_norm s d x).of_norm]
  exact tsum_congr fun _ => by unfold term; ring

theorem signed_price (h : ∀ t, ‖tail x d t‖ ≤ B) (hb : 0 < B)
    (hc : ∀ f : ℕ → ℂ, Bounded f → ‖core s d x f‖ ≤ M) (n : ℕ) :
    ‖signed x n d‖ ≤ B * M := by
  let f (t : ℕ) := (2 * gate x n d t - tail x d t) / (B:ℂ)
  have hf : Bounded f := by
    intro t
    unfold f
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,div_le_iff₀ hb,one_mul]
    by_cases ht : t ≤ n
    · rw [gate,ite_eq_left ht,show 2 * tail x d t - tail x d t = tail x d t by ring]
      exact h _
    rw [gate,ite_eq_right ht,mul_zero,zero_sub,norm_neg]
    exact h _
  have ht : Bounded (tail x d) := fun _ => unit_norm _
  have he : signed x n d = (B:ℂ) * core s d x f := by
    have hb' : (B:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [signed,← uncut x d,pulse,core_two d x (gate_norm x n d) ht,core,core,← tsum_mul_left]
    refine tsum_congr fun _ => ?_
    unfold term f
    field_simp
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  exact mul_le_mul_of_nonneg_left (hc _ hf) hb.le

theorem marked_price (h : s ≤ d) (hm : Bound s M) (hx : IsUnit x) (n : ℕ) :
    ‖signed x n d‖ ≤ M := by
  let F := waitAvg (d-s) (finishBy n)
  have hf := (finishBy_test n).avg (d-s)
  let f (t : ℕ) := (F t : ℂ)
  have hb : Bounded f := by
    intro t
    rw [show f t = (F t : ℂ) by rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf t).1]
    exact (hf t).2
  have hg : Bounded (fun t => 2 * f t - 1) := by
    intro t
    have he : 2 * f t - 1 = ((2 * F t - 1 : ℝ) : ℂ) := by simp [f]
    change ‖2 * f t - 1‖ ≤ 1
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_le]
    have hh : 0 ≤ F t ∧ F t ≤ 1 := hf t
    constructor <;> linarith only [hh.1,hh.2]
  have e : pulse x n d = dft s x f := by
    have he : gate x n d = fun t => (finishBy n t : ℂ) := by
      funext t
      unfold gate finishBy
      split <;> simp [full_tail x h]
    rw [pulse,he,selectCore_wait (finishBy_test n) h]
  have hu : Bounded (fun _ => 1) := fun _ => by simp
  rw [signed,e,← dft_one,dft,dft,core_two s x hb hu]
  exact hm x hx _ hg

theorem signed_edge (h : ∀ t, ‖tail x d t‖ ≤ B) (hU : ‖refLawDft s x‖ ≤ U)
    (n : ℕ) :
    ‖signed x n d‖ ≤ U + 2*B*min (waitAvg d (finishBy n) 0) (1-waitAvg d (finishBy n) 0) := by
  have hn : ‖(2:ℂ)‖ = 2 := by norm_num
  unfold signed
  rcases le_total (waitAvg d (finishBy n) 0) (1-waitAvg d (finishBy n) 0) with h'|h'
  · rw [min_eq_left h']
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,hn]
    linarith only [hU,pulse_le h n]
  rw [min_eq_right h',show 2 * pulse x n d - refLawDft s x =
    refLawDft s x - 2*(refLawDft s x - pulse x n d) by ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,hn]
  linarith only [hU,rest_le h n]

theorem signed_full (x : ResidueGroup s) (n : ℕ) : signed x n 0 = refLawDft s x := by
  rw [signed,pulse_full]
  ring

theorem difference_le (x : ResidueGroup s) (n a b : ℕ) :
    ‖pulse x n a - pulse x n b‖ ≤ (‖signed x n a‖ + ‖signed x n b‖) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,← Complex.norm_ofNat (n:=2),
    ← norm_mul, show 2 * (pulse x n a - pulse x n b) = signed x n a - signed x n b by
      unfold signed; ring]
  exact norm_sub_le ..

#print axioms signed_price
#print axioms marked_price
#print axioms signed_edge
#print axioms difference_le
end
end CollatzLocal.Narrow.Anchor
end
