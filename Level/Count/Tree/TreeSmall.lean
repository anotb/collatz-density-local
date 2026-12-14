module

public import Level.Count.Tree.TreeCut
public import Level.Count.Tree.TreeRows
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A shorter period for the inverse tree

The exponent 1791/2000 permits a 17-trit weight table. The output is
a set of at least 2^16047 pairwise incomparable units below 3^11315.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Small

open Real FourRoute Finset CollatzPosDens.Level.FixedTime

def armRow (w : ℕ → ℕ) (h : ℕ) : Prop :=
  268435456 * w (3 * h + 0) ≤ 77570243 * w (12 * h + 2) + 207470923 * w (4 * h + 0) ∧
  268435456 * w (3 * h + 0) ≤ 220 * (77570243 * w (12 * h + 2)) ∧
  268435456 * w (3 * h + 1) ≤ 77570243 * w (12 * h + 6) ∧
  268435456 * w (3 * h + 2) ≤ 77570243 * w (12 * h + 10) + 385948716 * w (2 * h + 1) ∧
  268435456 * w (3 * h + 2) ≤ 220 * (77570243 * w (12 * h + 10))

structure RowTable (M : ℕ) (v : ℕ → ℕ) : Prop where
  period : 0 < M
  tip : 0 < weightAt M v 1
  maximum : ∀ i < M, v i ≤ 61 * weightAt M v 1
  rows : ∀ h < M, armRow (weightAt M v) h

def PrincipalTable : Prop := ∃ M v, RowTable M v

variable {M : ℕ} {v : ℕ → ℕ}

theorem RowTable.all (c : RowTable M v) (h : ℕ) : armRow (weightAt M v) h := by
  have hr := c.rows (h % M) (Nat.mod_lt _ c.period)
  have he (a b : ℕ) : weightAt M v (a * (h % M) + b) = weightAt M v (a * h + b) :=
    congrArg v (((Nat.mod_modEq h M).mul_left a).add_right b)
  simpa only [armRow, he] using hr

theorem RowTable.bound (c : RowTable M v) (x : ℕ) :
    raw M v x ≤ 61 * raw M v 5 := c.maximum _ (Nat.mod_lt _ c.period)

theorem RowTable.expand (c : RowTable M v) {x : ℕ} (hx : x % 3 = 2) :
    268435456 * raw M v x ≤ 77570243 * raw M v (4 * x) ∨
    (268435456 * raw M v x ≤ 220 * (77570243 * raw M v (4 * x)) ∧
      ∃ y b f : ℕ, Second x y ∧ 3 * y ≤ f * x ∧ 0 < f ∧ 0 < b ∧
        b ^ 2000 * f ^ 1791 ≤ 268435456 ^ 2000 * 3 ^ 1791 ∧
        268435456 * raw M v x ≤ 77570243 * raw M v (4 * x) + b * raw M v y) := by
  let h := x / 9
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := c.all h
  rcases (show x = 9 * h + 2 ∨ x = 9 * h + 5 ∨ x = 9 * h + 8 by unfold h; omega) with
    he | he | he
  · have ha : raw M v x = weightAt M v (3 * h + 0) := by
      rw [raw, show x / 3 = 3 * h + 0 by omega]
    have hb : raw M v (4 * x) = weightAt M v (12 * h + 2) := by
      rw [raw, show 4 * x / 3 = 12 * h + 2 by omega]
    rw [ha,hb]
    refine Or.inr ⟨h₁, 12 * h + 2, 207470923, 4, ?_, by omega, by decide, by decide,
      by decide +kernel, ?_⟩
    · exact ⟨by omega, 6 * h + 1, 1, by decide, ⟨3 * h, by omega⟩, by omega, by omega⟩
    · rw [raw, show (12 * h + 2) / 3 = 4 * h + 0 by omega]
      exact h₀
  · left
    rw [raw,raw,show x / 3 = 3 * h + 1 by omega, show 4 * x / 3 = 12 * h + 6 by omega]
    exact h₂
  · have ha : raw M v x = weightAt M v (3 * h + 2) := by
      rw [raw, show x / 3 = 3 * h + 2 by omega]
    have hb : raw M v (4 * x) = weightAt M v (12 * h + 10) := by
      rw [raw, show 4 * x / 3 = 12 * h + 10 by omega]
    rw [ha,hb]
    refine Or.inr ⟨h₄, 6 * h + 5, 385948716, 2, ?_, by omega, by decide, by decide,
      by decide +kernel, ?_⟩
    · exact ⟨by omega, 6 * h + 5, 0, by decide, ⟨3 * h + 2, by omega⟩, by omega, by omega⟩
    · rw [raw, show (6 * h + 5) / 3 = 2 * h + 1 by omega]
      exact h₃

noncomputable def scaleAt (x : ℕ) : ℝ := exp (0.8955 * (log 5 - log x))

private theorem scale_pos (x : ℕ) : 0 < scaleAt x := exp_pos _

private theorem coefficient {b f g x y : ℕ}
    (hb : 0 < b) (hf : 0 < f) (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (h : b ^ 2000 * f ^ 1791 ≤ 268435456 ^ 2000 * g ^ 1791) (hxy : g * y ≤ f * x) :
    (b : ℝ) * scaleAt x ≤ 268435456 * scaleAt y := by
  have hc : (b : ℝ) ^ 2000 * (f : ℝ) ^ 1791 ≤ 268435456 ^ 2000 * (g : ℝ) ^ 1791 :=
    by exact_mod_cast h
  have he : (g : ℝ) * y ≤ (f : ℝ) * x := by exact_mod_cast hxy
  have h₁ := log_le_log (by positivity) hc
  have h₂ := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at h₁
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h₂
  push_cast at h₁
  unfold scaleAt
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_exp]
  linarith only [h₁,h₂]

private theorem main_scale {x : ℕ} (hx : 0 < x) :
    (77570243 : ℝ) * scaleAt x ≤ 268435456 * scaleAt (4 * x) := by
  have h := coefficient (x := x) (y := 4 * x) (g := 1) (f := 4) (b := 77570243)
    (by decide) (by decide) (by decide) hx (by omega) (by decide +kernel) (by omega)
  exact_mod_cast h

variable {M X : ℕ} {v : ℕ → ℕ}

noncomputable def densityWeight (M : ℕ) (v : ℕ → ℕ) (x : ℕ) : ℝ :=
  raw M v x * scaleAt x / raw M v 5

noncomputable def crossingCap (X : ℕ) : ℝ := 1220 / exp (0.8955 * log X)

private theorem cross_scale {x : ℕ} (hx : 0 < x) (hX : 0 < X) (h : X ≤ 4 * x) :
    scaleAt x ≤ 20 / exp (0.8955 * log X) := by
  have hh : (X : ℝ) ≤ 4 * x := by exact_mod_cast h
  have ht := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity)] at ht
  rw [scaleAt, le_div_iff₀ (exp_pos _), ← exp_add]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp,show (20 : ℝ) = 4 * 5 by norm_num,log_mul (by positivity) (by positivity)]
  linarith only [ht, log_nonneg (show (1:ℝ) ≤ 4 by norm_num),
    log_nonneg (show (1:ℝ) ≤ 5 by norm_num)]

private theorem raw_pos (c : RowTable M v) : (0:ℝ) < raw M v 5 :=
  Nat.cast_pos.mpr c.tip

theorem RowTable.cap (c : RowTable M v) (hX : 0 < X) :
    Capacity X (densityWeight M v) (crossingCap X) := by
  have ht := raw_pos c
  constructor
  · simp [densityWeight, scaleAt, ht.ne']
  · intro x hu hx
    have hh : (raw M v x : ℝ) ≤ 61 * raw M v 5 := by exact_mod_cast c.bound x
    have hs := cross_scale (show 0 < x by omega) hX hx
    rw [densityWeight, div_le_iff₀ ht, crossingCap]
    refine (mul_le_mul hh hs (scale_pos x).le (by positivity)).trans_eq ?_
    ring
  · intro x hx _
    have hx' : 0 < x := by omega
    have hp := mul_le_mul_of_nonneg_right (main_scale hx') (Nat.cast_nonneg (raw M v (4 * x)))
    rcases c.expand hx with h | ⟨h₁,y,b,f,s,hy,hf,hb,hbf,h₂⟩
    · left
      have hr : 268435456 * (raw M v x : ℝ) ≤ 77570243 * raw M v (4 * x) := by
        exact_mod_cast h
      rw [densityWeight,densityWeight]
      apply div_le_div_of_nonneg_right _ ht.le
      linarith only [hp, mul_le_mul_of_nonneg_right hr (scale_pos x).le]
    have hy' : 0 < y := by have := s.1; omega
    have hd := mul_le_mul_of_nonneg_right
      (coefficient hb hf (by decide : 0 < 3) hx' hy' hbf hy) (Nat.cast_nonneg (raw M v y))
    have hr : 268435456 * (raw M v x : ℝ) ≤ 220 * (77570243 * raw M v (4 * x)) :=
      by exact_mod_cast h₁
    have hs : 268435456 * (raw M v x : ℝ) ≤
        77570243 * raw M v (4 * x) + b * (raw M v y : ℝ) := by exact_mod_cast h₂
    have hlo : densityWeight M v x ≤ 220 * densityWeight M v (4 * x) := by
      rw [densityWeight,densityWeight,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ ht.le
      linarith only [hp, mul_le_mul_of_nonneg_right hr (scale_pos x).le]
    have hhi : densityWeight M v x ≤ densityWeight M v (4 * x) + densityWeight M v y := by
      rw [densityWeight,densityWeight,densityWeight,← add_div]
      apply div_le_div_of_nonneg_right _ ht.le
      linarith only [hp,hd,mul_le_mul_of_nonneg_right hs (scale_pos x).le]
    rcases le_or_gt (densityWeight M v x) (densityWeight M v (4 * x)) with hu | hu
    · exact Or.inl hu
    have hw : 0 < densityWeight M v x := lt_of_le_of_lt
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (scale_pos _).le) ht.le) hu
    let q := densityWeight M v (4 * x) / densityWeight M v x
    have hq : densityWeight M v x * q = densityWeight M v (4 * x) := by
      exact mul_div_cancel₀ _ hw.ne'
    refine Or.inr ⟨y,q,s,?_,(div_lt_one hw).mpr hu,hq.le,?_⟩
    · exact (le_div_iff₀ hw).mpr (by linarith only [hlo])
    · rw [mul_sub, mul_one, hq]
      linarith only [hhi]

private theorem total_scale {X : ℕ} (hx : X = 3 ^ 11315) :
    (2 : ℝ) ^ 16059 ≤ exp (0.8955 * log X) := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_exp, hx, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  push_cast
  linarith only [log_two_lt_d9, log_three_gt_d9]

private theorem spend {X : ℕ} (hx : X = 3 ^ 11315) :
    log X + 1 ≤ 0.7 * 0.0285 * 627690 := by
  rw [hx,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  push_cast
  linarith only [log_three_lt_d9]

private theorem ratio_bound {a b c : ℝ} (ha : 0 < a)
    (ht : a * 2 ^ 12 ≤ b) (hr : 0.30 * b ≤ 1220 * c) : a ≤ c := by
  linarith only [ha, ht, hr]

private theorem headcount {X c : ℕ} (hx : X = 3 ^ 11315)
    (h : 0.0285 * 627690 - log X ≤ 1 + 0.0285 * 627690 * crossingCap X * (c : ℝ)) :
    2 ^ 16047 ≤ c := by
  have hr : 0.30 ≤ crossingCap X * (c : ℝ) := by linarith only [spend hx,h]
  rw [crossingCap, div_mul_eq_mul_div, le_div_iff₀ (exp_pos _)] at hr
  have ht := total_scale hx
  rw [show 16059 = 16047 + 12 by decide, pow_add] at ht
  have hn : (2 : ℝ) ^ 16047 ≤ (c : ℝ) :=
    ratio_bound (pow_pos (by norm_num : (0 : ℝ) < 2) 16047) ht hr
  exact_mod_cast hn

/-- Every forward shortcut path contains at most one of the selected units. -/
theorem leaf_count (h : PrincipalTable) :
    ∃ A : Finset ℕ, 2 ^ 16047 ≤ A.card ∧
      (∀ x ∈ A, x < 3 ^ 11315 ∧ 3 ^ 11315 ≤ 4 * x ∧ ¬3 ∣ x ∧
        ∃ j ≤ 627690, ∃ E, Trace 5 x j E) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z i j, tmap^[i] z = x → tmap^[j] z = y → x = y := by
  obtain ⟨M,v,hv⟩ := h
  have hx : 5 < 3 ^ 11315 := lt_of_lt_of_le (by decide : 5 < 3 ^ 2)
    (Nat.pow_le_pow_right (by decide) (by decide))
  obtain ⟨A,ha,hb,hc⟩ := cut_bound (hv.cap (Nat.zero_lt_of_lt hx)) hx 627690
  have ht := headcount (c := A.card) rfl (by simpa only [Nat.cast_ofNat] using hc)
  exact ⟨A,ht,ha,hb⟩

end CollatzLocal.Narrow.Small
end
