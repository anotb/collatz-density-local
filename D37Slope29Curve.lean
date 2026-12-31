module
public import D37Slope29
public import D37NormalCurve
public import D37CoveBase
import Mathlib.Tactic.Linarith

/-! The loss uses the moving shift c, while the fee uses the independent
shift d. Monotonicity of the ratio at d and the endpoint comparison at c
are applied separately on every certified interval. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Slope29
open Normal Gauss Real Set
set_option exponentiation.threshold 65536
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {s : Slope} {i j m : ℕ}

private def Law (s : Slope) (i : ℕ) : Prop :=
  ∀ x ≥ node i, loss ((s.c:ℝ)/512) ((s.g:ℝ)/1024) x ≤
    price s.p (ratio ((s.d:ℝ)/512) x)

private theorem begin_walk (h : s.Valid) : Law s s.first := by
  intro x hx
  have hi := h.ordered.trans_lt h.end_lt
  have h₀ := initial_loss (C:=s.c) hi h.unit.le h.initial
  refine (loss_start (by positivity) h₀ hx).trans ?_
  exact le_trans (by simp [price] : 0 ≤ price s.p 1)
    (price_mono s.p (one_le_ratio (by positivity) _))

private theorem growth (s : Slope) (hi : i < 15325) :
    (Graph.lower (gain s.d i):ℝ)/2^80 ≤ ratio ((s.d:ℝ)/512) (node i) :=
  ratio_lower hi (Graph.lower_spec (gain s.d i))

private theorem advance (h : s.Valid) (hi : i < 15325) (hj : j < 15325)
    (step : s.step i j = true) (prev : Law s i) : Law s j := by
  intro x hx
  rcases le_total (node i) x with ha | ha
  · exact prev _ ha
  have hr := ratio_anti (by positivity : 0 ≤ (s.d:ℝ)/512) ha
  rcases loss_split (by positivity : 0 ≤ (s.c:ℝ)/512) ((s.g:ℝ)/1024) x with left | right
  · have hb := packet_loss (C:=s.c) (p:=s.p) (v:=Graph.lower (gain s.d i))
      hj h.unit.le (of_decide_eq_true step)
    exact (left _ hx).trans (hb.trans (price_mono s.p ((growth s hi).trans hr)))
  exact (right _ ha).trans ((prev _ le_rfl).trans (price_mono s.p hr))

private theorem traverse (h : s.Valid) (steps : Graph.Steps s.step i j)
    (hi : i < 15325) (prev : Law s i) : Law s j := by
  induction steps with
  | done => exact prev
  | cons _ hj step _ ih =>
    exact ih (Nat.lt_succ_of_le hj) (advance h hi (Nat.lt_succ_of_le hj) step prev)

theorem Slope.Valid.loss_bound (h : s.Valid) (hm : m ≤ s.width)
    {x : ℝ} (hx : (1:ℝ)/2^m ≤ cdf x) :
    loss ((s.c:ℝ)/512) ((s.g:ℝ)/1024) x ≤ price s.p (ratio ((s.d:ℝ)/512) x) := by
  rcases le_total (node s.last) x with hi | hi
  · exact traverse h h.trace (h.ordered.trans_lt h.end_lt) (begin_walk h) x hi
  have ht := tail_loss (by positivity : 0 ≤ (s.c:ℝ)/512) hx (h.tail hm)
  exact ht.trans (price_mono s.p ((growth s h.end_lt).trans (ratio_anti (by positivity) hi)))

theorem Slope.Valid.grid (h : s.Valid) (hm : m ≤ s.width) (hj : 0 < j) (hu : j ≤ 2^m) :
    (1-(s.g:ℝ)/1024)*log ((j:ℝ)/2^m) - log (Gauss.shift ((s.c:ℝ)/512) ((j:ℝ)/2^m)) ≤
      (s.p:ℝ)/2^24 * log 2 * (Gauss.shift ((s.d:ℝ)/512) ((j:ℝ)/2^m)*2^m/j - 1) := by
  rcases hu.eq_or_lt with he | he
  · subst j
    simp
  have hx : (j:ℝ)/2^m ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast he)⟩
  let x := quantile ((j:ℝ)/2^m)
  have hy : cdf x = (j:ℝ)/2^m := cdf_quantile hx
  have hl : 1/(2:ℝ)^m ≤ cdf x := by
    rw [hy]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 1 ≤ j from hj)
  have hz := h.loss_bound hm hl
  unfold loss price ratio at hz
  rw [hy,div_div_eq_mul_div] at hz
  rw [shift_eq _ hx,shift_eq _ hx]
  exact hz

private theorem rising {c : ℝ} (hj : j < 2^m) :
    shift c ((j:ℝ)/2^m) < shift c (((j+1:ℕ):ℝ)/2^m) := by
  have mem {a : ℕ} (ha : a ≤ 2^m) : (a:ℝ)/2^m ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast ha)⟩
  apply shift_strict c (mem hj.le) (mem (Nat.succ_le_of_lt hj))
  exact (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^m)).mpr (by push_cast; linarith)

theorem Slope.curve (h : s.ok = true) (hm : m ≤ s.width) :
    Cove.Curve (fun j => Gauss.shift ((s.c:ℝ)/512) ((j:ℝ)/2^m))
      (fun j => Gauss.shift ((s.d:ℝ)/512) ((j:ℝ)/2^m)) m ((s.g:ℝ)/1024) ((s.p:ℝ)/2^24) where
  slope := by positivity
  unit := (div_le_one (by norm_num)).mpr (by exact_mod_cast (Slope.valid h).unit.le)
  fee := by positivity
  zero := by simp
  pos _ hj := rising hj
  dec _ _ hij hj := decreasing (by positivity) hij hj
  zero' := by simp
  dec' _ _ hij hj := decreasing (by positivity) hij hj
  support _ hj hu := (Slope.valid h).grid hm hj hu

#print axioms Slope.Valid.loss_bound
#print axioms Slope.Valid.grid
#print axioms Slope.curve
end CollatzLocal.Narrow.DensityRoute.Port.Slope29
end
end
