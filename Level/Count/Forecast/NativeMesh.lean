module

public import Level.Count.Forecast.NativeGrid
public import Level.Count.Forecast.NativeTransfer

/-!
# Real step functions of the certificate

A left-closed convention fixes every endpoint. At an exact endpoint
either adjacent record gives the same accumulated integral.
-/

@[expose] public section
namespace CollatzLocal.Narrow.NativeGrid

open Finset MeasureTheory

variable {D : Data} {i j : ℕ}

theorem Verified.outer_spec (ok : Verified D) :
    x D 0 = 0 ∧ x D size = 268435456 ∧ u D 0 = 0 ∧ v D 0 = 0 ∧ w D 0 = 0 ∧
    f D size = 0 ∧ h D size = 0 ∧ 1000 * w D size ≤ 512 * 2 ^ 76 ∧
    1000 * (2 * u D size - w D size) ≤ 489 * 2 ^ 76 := by
  simpa only [ends, decide_eq_true_eq] using ok.outer

theorem Verified.spec (ok : Verified D) (hi : i < size) :
    let a := box D i (p D i) 1 0 2
    let b := box D i (q D i) 3 32768 4
    let d := x D (i+1) - x D i
    x D i < x D (i+1) ∧ f D i ≤ 2 * h D i ∧
    9966654 * 1500 * f D i ≤ 10000000 * (1500 * a.1 + 497 * b.1) ∧
    10000000 * (300 * a.2 + 109 * b.2) ≤ 10451048 * 300 * h D i ∧
    u D (i+1) = u D i + d * f D i ∧ v D (i+1) = v D i + d * h D i ∧
    w D (i+1) = w D i + d * (3 * f D i - 2 * h D i) := by
  simpa only [cell, decide_eq_true_eq] using ok.inner i hi

noncomputable def node (D : Data) (i : ℕ) : ℝ := x D i / (32768 : ℝ)
noncomputable def height (Y : ℕ → ℕ) (i : ℕ) : ℝ := Y i / (2 : ℝ)^60

noncomputable def panels (D : Data) (Y : ℕ → ℕ) : ℝ → ℝ :=
  ∑ i ∈ range size, (Set.Ico (node D i) (node D (i+1))).indicator (fun _ => height Y i)

theorem panels_int (D : Data) (Y : ℕ → ℕ) (a b : ℝ) :
    IntervalIntegrable (panels D Y) volume a b := by
  unfold panels
  refine IntervalIntegrable.sum _ fun i _ => ⟨?_, ?_⟩
  · exact (intervalIntegrable_const (c := height Y i) (a := a) (b := b)
      (μ := volume)).1.indicator measurableSet_Ico
  · exact (intervalIntegrable_const (c := height Y i) (a := a) (b := b)
      (μ := volume)).2.indicator measurableSet_Ico

theorem Verified.first (ok : Verified D) : node D 0 = 0 := by
  rw [node, ok.outer_spec.1, Nat.cast_zero, zero_div]

theorem Verified.final (ok : Verified D) : node D size = 8192 := by
  rw [node, ok.outer_spec.2.1]; norm_num

theorem Verified.lt (ok : Verified D) (hi : i < size) : node D i < node D (i+1) :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr (ok.spec hi).1) (by norm_num)

theorem Verified.mono (ok : Verified D) (hij : i ≤ j) (hj : j ≤ size) :
    node D i ≤ node D j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (ok.lt hj).le

theorem Verified.locate (ok : Verified D) {r : ℝ} (hl : 0 ≤ r) (hr : r < 8192) :
    ∃ i < size, node D i ≤ r ∧ r < node D (i+1) := by
  have hs : ∀ n ≤ size, r < node D n → ∃ i < n, node D i ≤ r ∧ r < node D (i+1) := by
    intro n
    induction n with
    | zero =>
      intro _ h
      rw [ok.first] at h
      exact (not_lt.mpr hl h).elim
    | succ n ih =>
      intro hn h
      rcases le_or_gt (node D n) r with h0 | h0
      · exact ⟨n, Nat.lt_succ_self _, h0, h⟩
      obtain ⟨i,hi,h1,h2⟩ := ih (by omega) h0
      exact ⟨i, by omega, h1, h2⟩
  exact hs size le_rfl (ok.final.symm ▸ hr)

theorem Verified.panel (ok : Verified D) (Y : ℕ → ℕ) (hi : i < size)
    {r : ℝ} (hl : node D i ≤ r) (hr : r < node D (i+1)) :
    panels D Y r = height Y i := by
  rw [panels, Finset.sum_apply, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · exact Set.indicator_of_mem
      (show r ∈ Set.Ico (node D i) (node D (i+1)) from ⟨hl,hr⟩) _
  intro j hj hne
  apply Set.indicator_of_notMem
  intro hm
  have hu := mem_range.mp hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge ((ok.mono h hi.le).trans hl)) hm.2
  · exact (not_lt_of_ge ((ok.mono h hu.le).trans hm.1)) hr

theorem Verified.outside (ok : Verified D) (Y : ℕ → ℕ)
    {r : ℝ} (hr : r < 0 ∨ 8192 ≤ r) : panels D Y r = 0 := by
  rw [panels, Finset.sum_apply]
  refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
  intro hm
  have hu := mem_range.mp hi
  rcases hr with h | h
  · have hh := ok.mono (Nat.zero_le i) hu.le
    rw [ok.first] at hh
    exact (not_lt_of_ge (hh.trans hm.1)) h
  · have hh := ok.mono (Nat.succ_le_of_lt hu) le_rfl
    rw [ok.final] at hh
    exact (not_lt_of_ge (hh.trans h)) hm.2

/-- Difference equation for a running integral in integer units. -/
structure Primitive (D : Data) (Y C : ℕ → ℕ) : Prop where
  zero : C 0 = 0
  next : ∀ i < size, C (i+1) = C i + (x D (i+1) - x D i) * Y i

variable {Y C : ℕ → ℕ}

theorem Verified.partial (ok : Verified D) (Y : ℕ → ℕ) (hi : i < size)
    {r : ℝ} (ha : node D i ≤ r) (hb : r ≤ node D (i + 1)) :
    (∫ t in node D i..r, panels D Y t) = (r - node D i) * height Y i := by
  have hh : Set.EqOn (panels D Y) (fun _ => height Y i) (Set.Ioo (node D i) r) :=
    fun _ hx => ok.panel Y hi hx.1.le (hx.2.trans_le hb)
  rw [intervalIntegral.integral_congr_Ioo_of_le ha hh, intervalIntegral.integral_const, smul_eq_mul]

theorem Primitive.integral (pr : Primitive D Y C) (ok : Verified D) (hi : i ≤ size) :
    (∫ t in (0 : ℝ)..node D i, panels D Y t) = C i / (2 : ℝ)^75 := by
  induction i with
  | zero => rw [ok.first, intervalIntegral.integral_same, pr.zero, Nat.cast_zero, zero_div]
  | succ i ih =>
    have h0 : i < size := hi
    rw [← intervalIntegral.integral_add_adjacent_intervals (panels_int D Y 0 (node D i))
      (panels_int D Y _ _), ih h0.le, ok.partial Y h0 (ok.lt h0).le le_rfl,
      pr.next i h0, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (ok.spec h0).1.le,
      height, node, node]
    ring

theorem Verified.primF (ok : Verified D) : Primitive D (f D) (u D) :=
  ⟨ok.outer_spec.2.2.1, fun _ hi => (ok.spec hi).2.2.2.2.1⟩

theorem Verified.primH (ok : Verified D) : Primitive D (h D) (v D) :=
  ⟨ok.outer_spec.2.2.2.1, fun _ hi => (ok.spec hi).2.2.2.2.2.1⟩

def low (D : Data) (i : ℕ) := 3 * f D i - 2 * h D i

theorem Verified.primLow (ok : Verified D) : Primitive D (low D) (w D) :=
  ⟨ok.outer_spec.2.2.2.2.1, fun _ hi => (ok.spec hi).2.2.2.2.2.2⟩

end CollatzLocal.Narrow.NativeGrid
end
