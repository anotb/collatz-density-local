module
public import D37Normal
public import D37NormalHazard
public import D37NormalWalk
public import D37GraphWalk
public import D37PassBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option exponentiation.threshold 65536

/-! Directed log and expansion comparisons for a chain of selected endpoints. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Normal
open CollatzLocal.Narrow.Gauss Real
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def node (i : Nat) : ℝ := 6 - (i : ℝ) / 512
def price (p : Nat) (x : ℝ) := (p:ℝ)/2^24 * log 2 * (x - 1)

theorem price_mono (p : Nat) : Monotone (price p) := by
  intro x y hxy
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hxy 1)
    (mul_nonneg (by positivity) (log_pos (by norm_num : (1:ℝ) < 2)).le)

theorem log_lo {i : Nat} (hi : i < 15325) :
    65536 * log (cdf (node i)) + (lower i : ℝ) * log 2 ≤ 0 := by
  have hz : 0 < cdf (node i)^65536 * 2^lower i :=
    mul_pos (pow_pos (cdf_pos _) _) (by positivity)
  have h := Real.log_le_log hz (normal_table hi).1
  rw [Real.log_mul (pow_pos (cdf_pos _) _).ne' (by positivity),
    Real.log_pow, Real.log_pow, Real.log_one] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

theorem log_hi {i : Nat} (hi : i < 15325) :
    0 ≤ 65536 * log (cdf (node i)) + (upper i : ℝ) * log 2 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 1) (normal_table hi).2
  rw [Real.log_mul (pow_pos (cdf_pos _) _).ne' (by positivity),
    Real.log_pow, Real.log_pow, Real.log_one] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

theorem node_cdf (i C : Nat) :
    cdf (node (i-C)) ≤ cdf (node i + (C:ℝ)/512) := by
  apply cdf_strict.monotone
  have h : (i : ℝ) ≤ ↑(i-C) + (C : ℝ) := by
    exact_mod_cast (show i ≤ i-C+C by omega)
  unfold node
  linarith

theorem ratio_pow {i C : Nat} (hi : i < 15325) :
    (2 : ℝ)^gain C i ≤ ratio ((C:ℝ)/512) (node i) ^ 65536 := by
  rcases le_total (lower i) (upper (i-C)) with h | h
  · rw [gain, Nat.sub_eq_zero_of_le h, pow_zero]
    exact one_le_pow₀ (one_le_ratio (by positivity) _)
  have hb := (normal_table (i := i-C) (by omega)).2
  have hm := pow_le_pow_left₀ (cdf_pos (node (i-C))).le (node_cdf i C) 65536
  rw [ratio, div_pow, le_div_iff₀ (pow_pos (cdf_pos _) _)]
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 2^upper (i-C))).mp
  rw [mul_comm ((2:ℝ)^gain C i), mul_assoc, ← pow_add, gain, Nat.sub_add_cancel h]
  exact (normal_table hi).1.trans
    (hb.trans (mul_le_mul_of_nonneg_right hm (by positivity)))

theorem cast_power {v n p w : Nat} (hw : 0 < w)
    (hv : v^n ≤ 2^p * w^n) :
    ((v:ℝ)/w)^n ≤ 2^p := by
  have h : (0:ℝ) < w := by exact_mod_cast hw
  rw [div_pow, div_le_iff₀ (pow_pos h _)]
  exact_mod_cast hv

theorem ratio_lower {i C v : Nat} (hi : i < 15325)
    (hv : v^65536 ≤ 2^(gain C i) * (2^80)^65536) :
    (v:ℝ) / 2^80 ≤ ratio ((C:ℝ)/512) (node i) := by
  have h := cast_power (v := v) (w := 2^80) (n := 65536) (p := gain C i)
    (Nat.pow_pos (by decide)) hv
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  have hc : 0 ≤ (C:ℝ)/512 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hz : (0:ℝ) ≤ (v:ℝ)/2^80 :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  exact (pow_le_pow_iff_left₀ hz
    (zero_le_one.trans (one_le_ratio hc (node i))) (by decide : 65536 ≠ 0)).mp
      (h.trans (ratio_pow (C := C) hi))

theorem upper_loss {i g : Nat} (C : Nat) (hi : i < 15325) (hg : g ≤ 1024) :
    67108864 * loss ((C:ℝ)/512) ((g:ℝ)/1024) (node i) ≤
      (1024*(upper (i-C):ℝ) - (1024-(g:ℝ))*(lower i:ℝ)) * log 2 := by
  have hg' : 0 ≤ 1024 - (g : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast hg)
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hg' (log_lo hi)
  have h₂ := log_hi (i := i-C) (by omega)
  have h₃ := Real.log_le_log (cdf_pos _) (node_cdf i C)
  unfold loss
  linarith only [h₁,h₂,h₃]

theorem initial_loss {C g i : Nat} (hi : i < 15325) (hg : g ≤ 1024)
    (h : 1024 * upper (i-C) ≤ (1024-g) * lower i) :
    loss ((C:ℝ)/512) ((g:ℝ)/1024) (node i) ≤ 0 := by
  have ht : (1024:ℝ)*(upper (i-C):ℝ) ≤ (1024-(g:ℝ))*(lower i:ℝ) := by
    have hz : ((1024 * upper (i-C) : Nat) : ℝ) ≤ (((1024-g)*lower i:Nat):ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub hg] at hz
    exact hz
  have hz := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
    (log_pos (by norm_num : (1:ℝ) < 2)).le
  linarith only [upper_loss C hi hg, hz]

theorem packet_loss {C g p i v : Nat} (hi : i < 15325) (hg : g ≤ 1024)
    (h : 1024*upper (i-C) * 2^78 + p*2^80 ≤ (1024-g)*lower i * 2^78 + p*v) :
    loss ((C:ℝ)/512) ((g:ℝ)/1024) (node i) ≤ price p (v / (2:ℝ)^80) := by
  have hz := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast [Nat.cast_sub hg] at hz
  have ht := mul_le_mul_of_nonneg_right hz (log_pos (by norm_num : (1:ℝ) < 2)).le
  unfold price
  linarith only [upper_loss C hi hg, ht]

theorem tail_loss {g m p v : Nat} {c x : ℝ} (hc : 0 ≤ c)
    (hx : (1:ℝ) / 2^m ≤ cdf x)
    (h : g*m*2^104 + p*2^80*1024 ≤ p*v*1024) :
    loss c ((g:ℝ)/1024) x ≤ price p (v / (2:ℝ)^80) := by
  have hz := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hz
  have ht := mul_le_mul_of_nonneg_right hz (log_pos (by norm_num : (1:ℝ) < 2)).le
  have h₁ := Real.log_le_log (by positivity) hx
  rw [Real.log_div one_ne_zero (by positivity), Real.log_pow, Real.log_one] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) g)
  have h₃ := Real.log_le_log (cdf_pos x) (cdf_strict.monotone (le_add_of_nonneg_right hc))
  unfold loss price
  linarith only [ht,h₂,h₃]

theorem Walk.support {C g p i : Nat} (hg : g ≤ 1024) (h : Walk C g p i) :
    ∀ x ≥ node i, loss ((C:ℝ)/512) ((g:ℝ)/1024) x ≤
       price p (ratio ((C:ℝ)/512) x) := by
  have hc : 0 ≤ (C:ℝ)/512 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  induction h with
  | start i hi h =>
    intro x hx
    refine (loss_start hc (initial_loss hi hg h) hx).trans ?_
    exact le_trans (by simp [price] : 0 ≤ price p 1)
      (price_mono p (one_le_ratio hc _))
  | @step i prior j v _ hj hv bound ih =>
    intro x hx
    rcases le_total (node i) x with hi | hi
    · exact ih _ hi
    have hr := ratio_anti hc hi
    rcases loss_split hc ((g:ℝ)/1024) x with left | right
    · exact (left _ hx).trans ((packet_loss hj hg bound).trans
        (price_mono p ((ratio_lower (i := i) (C := C) (v := v) prior.index hv).trans hr)))
    · exact (right _ hi).trans ((ih _ le_rfl).trans (price_mono p hr))

theorem Supported.loss_bound {C g p m : Nat} (hg : g ≤ 1024) (h : Supported C g p m)
    {x : ℝ} (hx : (1:ℝ) / 2^m ≤ cdf x) :
    loss ((C:ℝ)/512) ((g:ℝ)/1024) x ≤ price p (ratio ((C:ℝ)/512) x) := by
  obtain ⟨i,v,w,hv,ht⟩ := h
  have hc : 0 ≤ (C:ℝ)/512 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  rcases le_total (node i) x with h | h
  · exact w.support hg x h
  exact (tail_loss hc hx ht).trans (price_mono p ((ratio_lower (i := i) (C := C) (v := v) w.index hv).trans (ratio_anti hc h)))

#print axioms ratio_lower
#print axioms Walk.support
#print axioms Supported.loss_bound
end CollatzLocal.Narrow.DensityRoute.Port.Normal
end
end

/-! Sampling a continuous normal shift on the finite probability grid. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Normal
open CollatzLocal.Narrow.Gauss Real Set
set_option maxHeartbeats 1000000

private theorem grid_mem {a m : Nat} (ha : a ≤ 2^m) :
    (a:ℝ)/2^m ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast ha)⟩

private theorem rising {c : ℝ} {a m : Nat} (ha : a < 2^m) :
    shift c ((a:ℝ)/2^m) < shift c (((a+1:Nat):ℝ)/2^m) := by
  apply shift_strict c (grid_mem ha.le) (grid_mem (Nat.succ_le_of_lt ha))
  exact (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^m)).mpr (by push_cast; linarith)

theorem decreasing {c : ℝ} (hc : 0 ≤ c) {a b m : Nat} (hab : a ≤ b) (hb : b < 2^m) :
    shift c (((b+1:Nat):ℝ)/2^m) - shift c ((b:ℝ)/2^m) ≤
    shift c (((a+1:Nat):ℝ)/2^m) - shift c ((a:ℝ)/2^m) := by
  let x := (a:ℝ)/2^m
  let y := ((b+1:Nat):ℝ)/2^m
  have hx : x ∈ Icc (0:ℝ) 1 := grid_mem (hab.trans hb.le)
  have hy : y ∈ Icc (0:ℝ) 1 := grid_mem (Nat.succ_le_of_lt hb)
  let d := (b:ℝ) + 1 - (a:ℝ)
  have hba : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
  have hd : 1 ≤ d := by unfold d; linarith
  have hd' : 0 < d := zero_lt_one.trans_le hd
  let t : ℝ := 1/d
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hd').mpr hd)
  have h₁ := (shift_concave hc).2 hx hy ht hu (by ring)
  have h₂ := (shift_concave hc).2 hx hy hu ht (by ring)
  simp only [smul_eq_mul] at h₁ h₂
  have h₃ : t*x + (1-t)*y = (b:ℝ)/2^m := by
    unfold x y t
    push_cast
    field_simp
    unfold d
    ring
  have h₄ : (1-t)*x + t*y = ((a+1:Nat):ℝ)/2^m := by
    unfold x y t
    push_cast
    field_simp
    unfold d
    ring
  rw [h₃] at h₁
  rw [h₄] at h₂
  change shift c y - _ ≤ _ - shift c x
  linarith only [h₁,h₂]

theorem Supported.grid {C g p m j : Nat} (hg : g ≤ 1024) (h : Supported C g p m)
    (hj : 0 < j) (hm : j ≤ 2^m) :
    (1 - (g:ℝ)/1024) * log ((j:ℝ)/2^m) -
      log (shift ((C:ℝ)/512) ((j:ℝ)/2^m)) ≤
      (p:ℝ)/2^24 * log 2 * (shift ((C:ℝ)/512) ((j:ℝ)/2^m) * 2^m / j - 1) := by
  rcases hm.eq_or_lt with he | he
  · subst j
    simp
  have hx : (j:ℝ)/2^m ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast he)⟩
  let x := quantile ((j:ℝ)/2^m)
  have hy : cdf x = (j:ℝ)/2^m := cdf_quantile hx
  have hl : 1 / (2:ℝ)^m ≤ cdf x := by
    rw [hy]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 1 ≤ j from hj)
  have hz := h.loss_bound hg hl
  unfold loss price ratio at hz
  rw [hy, div_div_eq_mul_div] at hz
  rw [shift_eq _ hx]
  exact hz

theorem curve {C g p m : Nat} (hg : g ≤ 1024) (h : Supported C g p m) :
    Pass.Curve (fun j => shift ((C:ℝ)/512) ((j:ℝ)/2^m)) m ((g:ℝ)/1024) ((p:ℝ)/2^24) where
  slope := by positivity
  unit := (div_le_one (by norm_num)).mpr (by exact_mod_cast hg)
  fee := by positivity
  zero := by simp
  pos j hj := rising hj
  dec i j hij hj := decreasing (by positivity) hij hj
  support j hj h' := h.grid hg hj h'

#print axioms Supported.grid
#print axioms curve
end CollatzLocal.Narrow.DensityRoute.Port.Normal
end
end

/-! A supporting line for the truncated binary deficit. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Normal
open CollatzLocal.Narrow.Gauss Real Set
set_option maxHeartbeats 1200000

def belowLine (s : Graph.Line) (e t : ℝ) : Prop :=
  (s.dx:ℝ) * t + (s.x:ℝ) * s.dy ≤
    (s.y:ℝ) * s.dx + ((Graph.R:ℝ)*e + Graph.tolerance) * s.dy

theorem belowLine.mono {s : Graph.Line} {e u v : ℝ} (h : belowLine s e v)
    (h' : u ≤ v) : belowLine s e u :=
  (add_le_add_left (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg s.dx)) _).trans h

theorem belowLine.of_nat {s : Graph.Line} {e : ℝ} {w j : Nat}
    (h : s.dx * upper j + s.x*s.dy ≤ s.y*s.dx + (w+Graph.tolerance)*s.dy)
    (hw : (w : ℝ) ≤ (Graph.R:ℝ) * e) : belowLine s e (upper j) := by
  have ht := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at ht
  exact ht.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (add_le_add_left hw _) (Nat.cast_nonneg s.dy)) _)

theorem ratio_root {C i r : Nat} (hi : i < 15325) (hr : 0 < r)
    {e : ℝ} (he : 1 ≤ e) (h : ratio ((C:ℝ)/512) (node i) ≤ e^r) :
    (Graph.lower (gain C i / r) : ℝ) ≤ (Graph.R:ℝ)*e := by
  let t := gain C i / r
  have hR : (0:ℝ) < Graph.R := by exact_mod_cast Graph.posR
  have hd : ((Graph.lower t : ℝ) / Graph.R)^65536 ≤ (2:ℝ)^t :=
    cast_power (v:=Graph.lower t) (w:=Graph.R) (n:=65536) (p:=t) Graph.posR (Graph.lower_spec t)
  have h₁ : (((Graph.lower t:ℝ) / Graph.R)^65536)^r ≤ (e^65536)^r := by
    calc
      _ ≤ ((2:ℝ)^t)^r := pow_le_pow_left₀ (by positivity) hd r
      _ ≤ (2:ℝ)^gain C i := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self _ _)
      _ ≤ _ := by
        rw [← pow_mul, Nat.mul_comm 65536 r, pow_mul]
        exact (ratio_pow hi).trans (pow_le_pow_left₀
          (zero_le_one.trans (one_le_ratio (by positivity) _)) h _)
  have h₀ : 0 ≤ e := zero_le_one.trans he
  have h₂ := (pow_le_pow_iff_left₀ (by positivity : 0 ≤ ((Graph.lower t : ℝ) / Graph.R)^65536)
    (pow_nonneg h₀ 65536) hr.ne').mp h₁
  rw [mul_comm]
  exact (div_le_iff₀ hR).mp ((pow_le_pow_iff_left₀ (by positivity) h₀ (by decide : 65536 ≠ 0)).mp h₂)

private theorem interval_height {i : Nat} (hi : i < 15325) {q : ℝ}
    (h : cdf (node i) ≤ q) : -65536 * log q / log 2 ≤ upper i := by
  apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
  linarith only [log_hi hi, Real.log_le_log (cdf_pos _) h]

private theorem steps_bound {s : Graph.Line} (hr : 0 < s.r)
    {q e : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) (he : 1 ≤ e)
    (hf : shift ((s.c:ℝ)/512) q ≤ q * e^s.r) {i k : Nat}
    (steps : Graph.Steps s.step i k) (hk : 51*65536 ≤ lower k)
    (h0 : i < 15325) (h1 : belowLine s e (upper i)) :
    belowLine s e (min (51*65536) (-65536 * log q / log 2)) := by
  induction steps with
  | done k =>
    have hb : lower k ≤ upper k := by
      have h₁ := log_lo h0
      have h₂ := log_hi h0
      have h₃ : (lower k:ℝ) * log 2 ≤ (upper k:ℝ) * log 2 := by linarith only [h₁,h₂]
      exact_mod_cast (mul_le_mul_iff_left₀ (log_pos (by norm_num : (1:ℝ)<2))).mp h₃
    exact h1.mono ((min_le_left _ _).trans (by exact_mod_cast hk.trans hb))
  | @cons i j t _ hj hit _ ih =>
    rcases le_or_gt (cdf (node i)) q with h | h
    · exact h1.mono ((min_le_right _ _).trans (interval_height h0 h))
    have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hq.1, h.trans (cdf_lt_one _)⟩
    have h₁ : quantile q ≤ node i := cdf_strict.le_iff_le.mp (by rw [cdf_quantile hq']; exact h.le)
    have h₂ : ratio ((s.c:ℝ)/512) (quantile q) ≤ e^s.r := by
      rw [ratio, cdf_quantile hq', div_le_iff₀ hq.1, mul_comm]
      rwa [shift_eq _ hq'] at hf
    have h₃ := ratio_root h0 hr he ((ratio_anti (by positivity : 0 ≤ (s.c:ℝ)/512) h₁).trans h₂)
    apply ih hk (by omega)
    exact belowLine.of_nat (j:=j) (of_decide_eq_true hit) h₃

theorem line_bound {s : Graph.Line} (hs : s.ok = true)
    {q e : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) (he : 1 ≤ e)
    (hf : shift ((s.c:ℝ)/512) q ≤ q * e^s.r) :
    belowLine s e (min (51*65536) (-65536 * log q / log 2)) := by
  have ht := Graph.Line.trace hs
  simp only [Graph.Line.ok, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact steps_bound hs.1.1.2.2 hq he hf ht (by decide +kernel) (by decide)
    (belowLine.of_nat hs.1.2 (le_mul_of_one_le_right (Nat.cast_nonneg _) he))

#print axioms ratio_root
#print axioms line_bound
end CollatzLocal.Narrow.DensityRoute.Port.Normal
end
end

/-!
A linear bound on shifted deficits. The excess beyond 51 bits is paid
with the number of levels. The coefficient 2⁻³⁴ is in units of 2⁻¹⁶ bits.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Normal
open CollatzLocal.Narrow.Gauss Real Finset
set_option maxHeartbeats 1800000

def intercept (s : Graph.Line) : ℝ :=
  (s.y:ℝ) + ((Graph.tolerance:ℝ) - s.x) * s.dy / s.dx
def slope (s : Graph.Line) : ℝ := (Graph.R:ℝ) * s.dy / s.dx

private theorem line_pos {s : Graph.Line} (hs : s.ok = true) :
    0 < (s.dx:ℝ) ∧ 0 < s.r := by
  simp only [Graph.Line.ok, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact ⟨by exact_mod_cast hs.1.1.1, hs.1.1.2.2⟩

private theorem line_affine {s : Graph.Line} (hs : s.ok = true)
    {e t : ℝ} (h : belowLine s e t) : t ≤ intercept s + slope s * e := by
  have hd := (line_pos hs).1
  unfold intercept slope
  unfold belowLine at h
  field_simp
  linarith only [h]

private theorem truncate {q : ℝ} (hq : 0 < q) :
    -65536 * log q / log 2 ≤ min (51*65536) (-65536 * log q / log 2) +
      1 / (2^34*q) := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hl' : (1:ℝ)/2 ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  rw [← min_add_add_right]
  refine le_min ?_ (le_add_of_nonneg_right (by positivity))
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (2^51*q) by positivity)
  rw [Real.log_div one_ne_zero (by positivity), Real.log_mul (by positivity) hq.ne',
    Real.log_pow, Real.log_one, Nat.cast_ofNat] at h
  have h₁ := mul_le_mul_of_nonneg_right hl' (by positivity : (0:ℝ) ≤ 1 / (2^34*q))
  rw [div_le_iff₀ hl]
  have h₂ : (65536:ℝ) * (1/(2^51*q)) = (1/2) * (1/(2^34*q)) := by field_simp; ring
  linarith only [h,h₁,h₂]

private theorem expanded {s : Graph.Line} (hs : s.ok = true)
    {p U w : ℝ} (hp : p ∈ Set.Ioc (0:ℝ) 1) (hu : 1 ≤ U) (hw : 1 ≤ w)
    (h : shift ((s.c:ℝ)/512) p ≤ p * w^s.r) :
    -65536 * log (p/U) / log 2 ≤ intercept s + slope s * (U*w) +
      1 / (2^34*(p/U)) := by
  have hu' := zero_lt_one.trans_le hu
  have hq : p/U ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨div_pos hp.1 hu', (div_le_one hu').mpr (hp.2.trans hu)⟩
  have hf : shift ((s.c:ℝ)/512) (p/U) ≤ p/U * (U*w)^s.r := by
    have h₁ : p/U ≤ p := div_le_self hp.1.le hu
    have h₂ := shift_mono ((s.c:ℝ)/512) (Set.Ioc_subset_Icc_self hq)
      (Set.Ioc_subset_Icc_self hp) h₁
    refine (h₂.trans h).trans ?_
    rw [mul_pow, ← mul_assoc]
    have hr : U ≤ U^s.r := le_self_pow₀ hu (line_pos hs).2.ne'
    have h₃ := mul_le_mul_of_nonneg_left hr hq.1.le
    rw [div_mul_cancel₀ _ hu'.ne'] at h₃
    exact mul_le_mul_of_nonneg_right h₃ (pow_nonneg (zero_le_one.trans hw) _)
  exact (truncate hq.1).trans (add_le_add_left
    (line_affine hs (line_bound hs hq (one_le_mul_of_one_le_of_one_le hu hw) hf)) _)

private theorem mean_bound {s : Graph.Line} {n : Nat} {δ U : ℝ} {W : Nat → ℝ}
    (hs : s.ok = true) (hu : 1 ≤ U) (hlog : log U = δ * log 2)
    (hw : ∀ j : Nat, j ≤ 2^n → (j:ℝ) ≤ W j)
    (hexp : ∀ j : Nat, 0 < j → j ≤ 2^n →
      shift ((s.c:ℝ)/512) ((j:ℝ)/2^n) ≤ ((j:ℝ)/2^n) * (W j / j)^s.r)
    (j : Nat) (hj : j ≤ 2^n) :
    (j:ℝ) * (((n:ℝ) + δ) * log 2 - log j) ≤
      (intercept s * (log 2 / 65536)) * j +
      (slope s * U * (log 2 / 65536)) * W j +
      (2^n * U / 2^34 * (log 2 / 65536)) := by
  have hu' := zero_lt_one.trans_le hu
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hd : 0 ≤ slope s := by unfold slope; positivity
  rcases Nat.eq_zero_or_pos j with h | h
  · subst j
    have h₀ : 0 ≤ W 0 := by simpa using hw 0 hj
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    positivity
  have hj' : (0:ℝ) < j := by exact_mod_cast h
  have hp : (j:ℝ)/2^n ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hj)⟩
  have hv := expanded hs hp hu ((one_le_div hj').mpr (hw j hj)) (hexp j h hj)
  calc
    _ = (j * (log 2 / 65536)) * (-65536 * log ((j:ℝ)/2^n/U) / log 2) := by
      rw [Real.log_div hp.1.ne' hu'.ne', hlog, Real.log_div hj'.ne' (by positivity), Real.log_pow]
      field_simp
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ j*(log 2 / 65536))).trans
        (le_of_eq (by field_simp))

private theorem cap {s : Graph.Line} {w : Nat} {R U : ℝ}
    (hs : s.ok = true) (hr : (Graph.R:ℝ)*U*R ≤ (Graph.upper w : ℝ)) :
    intercept s + slope s * U * R + 1 ≤ (s.cost w : ℝ) := by
  have hd := (line_pos hs).1
  have hd' : 0 < s.dx := by exact_mod_cast hd
  let z := Graph.upper w + Graph.tolerance - s.x
  let k := (s.dy*z + s.dx - 1)/s.dx
  have hn : Graph.upper w + Graph.tolerance ≤ s.x + z := by unfold z; omega
  have hk : s.dy*z ≤ k*s.dx := by
    have h := Nat.div_add_mod (s.dy*z + s.dx - 1) s.dx
    have h' := Nat.mod_lt (s.dy*z + s.dx - 1) hd'
    rw [Nat.mul_comm] at h
    unfold k
    omega
  have ht : (Graph.R:ℝ)*U*R + Graph.tolerance ≤ s.x + (z:ℝ) :=
    (add_le_add_left hr _).trans (by exact_mod_cast hn)
  have h₁ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg s.dy)
  have h₂ : (s.dy:ℝ)*z ≤ (k:ℝ)*s.dx := by exact_mod_cast hk
  change _ ≤ ((s.y + k + 1 : Nat):ℝ)
  push_cast
  unfold intercept slope
  field_simp
  linarith only [h₁,h₂]

theorem ordinary {s : Graph.Line} {w a b m : Nat} {L : Finset ℤ}
    {R U δ : ℝ} {W : Nat → ℝ}
    (hs : s.ok = true) (hL : L.Nonempty) (hd : 0 ≤ δ) (hab : a ≤ b) (hb : b ≤ m)
    (hl : ∀ z ∈ L, Pass.rem m z = z) (hu : 1 ≤ U) (hlog : log U = δ * log 2)
    (ht : (2:ℝ)^m * U ≤ 2^34 * (L.card : ℝ))
    (hr : (Graph.R:ℝ) * U * R ≤ (Graph.upper w : ℝ))
    (hw : ∀ j : Nat, j ≤ 2^(b-a) → (j:ℝ) ≤ W j)
    (hexp : ∀ j : Nat, 0 < j → j ≤ 2^(b-a) →
      shift ((s.c:ℝ)/512) ((j:ℝ)/2^(b-a)) ≤ ((j:ℝ)/2^(b-a)) * (W j / j)^s.r)
    (bound : (∑ u ∈ L.image (Pass.rem a), Pass.cost L a b m W u) ≤ R * L.card) :
    65536 * (∑ i ∈ Ico a b, Pass.raised L δ i) ≤ (s.cost w : ℝ) := by
  have hU := zero_lt_one.trans_le hu
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₃ : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr hL
  have hp := Pass.ordinary hL hd hab hb hl
    (by unfold slope; positivity : 0 ≤ slope s * U * (log 2 / 65536))
    (by positivity : 0 ≤ (2:ℝ)^(b-a) * U / 2^34 * (log 2 / 65536))
    bound (mean_bound hs hu hlog hw hexp)
  have hg : (2:ℝ)^a * (2^(m-b) * 2^(b-a)) = 2^m := by
    rw [← pow_add, ← pow_add, show a+(m-b+(b-a)) = m by omega]
  have hlift : (2:ℝ)^a * (2^(m-b) * (2^(b-a)*U/2^34 * (log 2 / 65536))) =
      2^m*U/2^34 * (log 2 / 65536) := by rw [← hg]; ring
  rw [hlift] at hp
  have ht' := mul_le_mul_of_nonneg_right ht h₂.le
  have ha := mul_le_mul_of_nonneg_right (cap hs hr) (mul_pos h₃ h₂).le
  have hp' := (le_div_iff₀ (mul_pos h₃ h₂)).mp hp
  apply (mul_le_mul_iff_left₀ (mul_pos h₃ h₂)).mp
  linarith only [ht',ha,hp']

theorem ordinary_lift {s : Graph.Line} {w a b m : Nat} {L : Finset ℤ}
    {R : ℝ} {W : Nat → ℝ}
    (hs : s.ok = true) (hL : L.Nonempty) (hab : a ≤ b) (hb : b ≤ m)
    (hl : ∀ z ∈ L, Pass.rem m z = z)
    (ht : (2:ℝ)^m ≤ 2^34 * (L.card : ℝ))
    (hr : (Graph.R:ℝ) * R ≤ (Graph.upper w : ℝ))
    (hw : ∀ j : Nat, j ≤ 2^(b-a) → (j:ℝ) ≤ W j)
    (hexp : ∀ j : Nat, 0 < j → j ≤ 2^(b-a) →
      shift ((s.c:ℝ)/512) ((j:ℝ)/2^(b-a)) ≤ ((j:ℝ)/2^(b-a)) * (W j / j)^s.r)
    (bound : (∑ u ∈ L.image (Pass.rem a), Pass.cost L a b m W u) ≤ R * L.card) :
    65536 * (∑ i ∈ Ico a b, Pass.raised L 0 i) ≤ (s.cost w : ℝ) :=
  ordinary (U := 1) hs hL le_rfl hab hb hl le_rfl (by simp)
    (by simpa only [mul_one] using ht) (by simpa only [mul_one] using hr) hw hexp bound

#print axioms ordinary_lift
#print axioms ordinary
end CollatzLocal.Narrow.DensityRoute.Port.Normal
end
end
