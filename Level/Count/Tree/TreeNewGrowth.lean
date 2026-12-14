module

public import Level.Count.Tree.TreeCut
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lower bounds for the lifted principal tree

The exponent 1127/1250 permits an 18-trit weight table. The output is
a set of at least 2^16157 pairwise incomparable units below 3^11315.
-/

@[expose] public section
namespace CollatzLocal.Narrow.NewTree

open Real FourRoute Finset CollatzPosDens.Level.FixedTime

def armRow (w : ℕ → ℕ) (h : ℕ) : Prop :=
  268435456 * w (3 * h + 0) ≤ 76917044 * w (12 * h + 2) + 207107160 * w (4 * h + 0) ∧
  268435456 * w (3 * h + 0) ≤ 220 * (76917044 * w (12 * h + 2)) ∧
  268435456 * w (3 * h + 1) ≤ 76917044 * w (12 * h + 6) ∧
  268435456 * w (3 * h + 2) ≤ 76917044 * w (12 * h + 10) + 386904479 * w (2 * h + 1) ∧
  268435456 * w (3 * h + 2) ≤ 220 * (76917044 * w (12 * h + 10))

structure RowTable (v : ℕ → ℕ) : Prop where
  tip : 0 < v 1
  maximum : ∀ i, v i ≤ 61 * v 1
  rows : ∀ h, armRow v h

def PrincipalTable : Prop := ∃ v, RowTable v

def raw (v : ℕ → ℕ) (x : ℕ) : ℕ := v (x / 3)

variable {v : ℕ → ℕ}

theorem RowTable.bound (c : RowTable v) (x : ℕ) :
    raw v x ≤ 61 * raw v 5 := c.maximum _

theorem RowTable.expand (c : RowTable v) {x : ℕ} (hx : x % 3 = 2) :
    268435456 * raw v x ≤ 76917044 * raw v (4 * x) ∨
    (268435456 * raw v x ≤ 220 * (76917044 * raw v (4 * x)) ∧
      ∃ y b f : ℕ, Second x y ∧ 3 * y ≤ f * x ∧ 0 < f ∧ 0 < b ∧
        b ^ 1250 * f ^ 1127 ≤ 268435456 ^ 1250 * 3 ^ 1127 ∧
        268435456 * raw v x ≤ 76917044 * raw v (4 * x) + b * raw v y) := by
  let h := x / 9
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := c.rows h
  rcases (show x = 9 * h + 2 ∨ x = 9 * h + 5 ∨ x = 9 * h + 8 by unfold h; omega) with
    he | he | he
  · have ha : raw v x = v (3 * h + 0) := by
      rw [raw, show x / 3 = 3 * h + 0 by omega]
    have hb : raw v (4 * x) = v (12 * h + 2) := by
      rw [raw, show 4 * x / 3 = 12 * h + 2 by omega]
    rw [ha,hb]
    refine Or.inr ⟨h₁, 12 * h + 2, 207107160, 4, ?_, by omega, by decide, by decide,
      by decide +kernel, ?_⟩
    · exact ⟨by omega, 6 * h + 1, 1, by decide, ⟨3 * h, by omega⟩, by omega, by omega⟩
    · rw [raw, show (12 * h + 2) / 3 = 4 * h + 0 by omega]
      exact h₀
  · left
    rw [raw,raw,show x / 3 = 3 * h + 1 by omega, show 4 * x / 3 = 12 * h + 6 by omega]
    exact h₂
  · have ha : raw v x = v (3 * h + 2) := by
      rw [raw, show x / 3 = 3 * h + 2 by omega]
    have hb : raw v (4 * x) = v (12 * h + 10) := by
      rw [raw, show 4 * x / 3 = 12 * h + 10 by omega]
    rw [ha,hb]
    refine Or.inr ⟨h₄, 6 * h + 5, 386904479, 2, ?_, by omega, by decide, by decide,
      by decide +kernel, ?_⟩
    · exact ⟨by omega, 6 * h + 5, 0, by decide, ⟨3 * h + 2, by omega⟩, by omega, by omega⟩
    · rw [raw, show (6 * h + 5) / 3 = 2 * h + 1 by omega]
      exact h₃

noncomputable def scaleAt (x : ℕ) : ℝ := exp (0.9016 * (log 5 - log x))

private theorem scale_pos (x : ℕ) : 0 < scaleAt x := exp_pos _

private theorem coefficient {b f g x y : ℕ}
    (hb : 0 < b) (hf : 0 < f) (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (h : b ^ 1250 * f ^ 1127 ≤ 268435456 ^ 1250 * g ^ 1127) (hxy : g * y ≤ f * x) :
    (b : ℝ) * scaleAt x ≤ 268435456 * scaleAt y := by
  have hc : (b : ℝ) ^ 1250 * (f : ℝ) ^ 1127 ≤ 268435456 ^ 1250 * (g : ℝ) ^ 1127 :=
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
    (76917044 : ℝ) * scaleAt x ≤ 268435456 * scaleAt (4 * x) := by
  have h := coefficient (x := x) (y := 4 * x) (g := 1) (f := 4) (b := 76917044)
    (by decide) (by decide) (by decide) hx (by omega) (by decide +kernel) (by omega)
  exact_mod_cast h

variable {X : ℕ} {v : ℕ → ℕ}

noncomputable def densityWeight (v : ℕ → ℕ) (x : ℕ) : ℝ :=
  raw v x * scaleAt x / raw v 5

noncomputable def crossingCap (X : ℕ) : ℝ := 1220 / exp (0.9016 * log X)

private theorem cross_scale {x : ℕ} (hx : 0 < x) (hX : 0 < X) (h : X ≤ 4 * x) :
    scaleAt x ≤ 20 / exp (0.9016 * log X) := by
  have hh : (X : ℝ) ≤ 4 * x := by exact_mod_cast h
  have ht := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity)] at ht
  rw [scaleAt, le_div_iff₀ (exp_pos _), ← exp_add]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp,show (20 : ℝ) = 4 * 5 by norm_num,log_mul (by positivity) (by positivity)]
  linarith only [ht, log_nonneg (show (1:ℝ) ≤ 4 by norm_num),
    log_nonneg (show (1:ℝ) ≤ 5 by norm_num)]

private theorem raw_pos (c : RowTable v) : (0:ℝ) < raw v 5 :=
  Nat.cast_pos.mpr c.tip

theorem RowTable.cap (c : RowTable v) (hX : 0 < X) :
    Capacity X (densityWeight v) (crossingCap X) := by
  have ht := raw_pos c
  constructor
  · simp [densityWeight, scaleAt, ht.ne']
  · intro x hu hx
    have hh : (raw v x : ℝ) ≤ 61 * raw v 5 := by exact_mod_cast c.bound x
    have hs := cross_scale (show 0 < x by omega) hX hx
    rw [densityWeight, div_le_iff₀ ht, crossingCap]
    refine (mul_le_mul hh hs (scale_pos x).le (by positivity)).trans_eq ?_
    ring
  · intro x hx _
    have hx' : 0 < x := by omega
    have hp := mul_le_mul_of_nonneg_right (main_scale hx') (Nat.cast_nonneg (raw v (4 * x)))
    rcases c.expand hx with h | ⟨h₁,y,b,f,s,hy,hf,hb,hbf,h₂⟩
    · left
      have hr : 268435456 * (raw v x : ℝ) ≤ 76917044 * raw v (4 * x) := by
        exact_mod_cast h
      rw [densityWeight,densityWeight]
      apply div_le_div_of_nonneg_right _ ht.le
      linarith only [hp, mul_le_mul_of_nonneg_right hr (scale_pos x).le]
    have hy' : 0 < y := by have := s.1; omega
    have hd := mul_le_mul_of_nonneg_right
      (coefficient hb hf (by decide : 0 < 3) hx' hy' hbf hy) (Nat.cast_nonneg (raw v y))
    have hr : 268435456 * (raw v x : ℝ) ≤ 220 * (76917044 * raw v (4 * x)) :=
      by exact_mod_cast h₁
    have hs : 268435456 * (raw v x : ℝ) ≤
        76917044 * raw v (4 * x) + b * (raw v y : ℝ) := by exact_mod_cast h₂
    have hlo : densityWeight v x ≤ 220 * densityWeight v (4 * x) := by
      rw [densityWeight,densityWeight,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ ht.le
      linarith only [hp, mul_le_mul_of_nonneg_right hr (scale_pos x).le]
    have hhi : densityWeight v x ≤ densityWeight v (4 * x) + densityWeight v y := by
      rw [densityWeight,densityWeight,densityWeight,← add_div]
      apply div_le_div_of_nonneg_right _ ht.le
      linarith only [hp,hd,mul_le_mul_of_nonneg_right hs (scale_pos x).le]
    rcases le_or_gt (densityWeight v x) (densityWeight v (4 * x)) with hu | hu
    · exact Or.inl hu
    have hw : 0 < densityWeight v x := lt_of_le_of_lt
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (scale_pos _).le) ht.le) hu
    let q := densityWeight v (4 * x) / densityWeight v x
    have hq : densityWeight v x * q = densityWeight v (4 * x) := by
      exact mul_div_cancel₀ _ hw.ne'
    refine Or.inr ⟨y,q,s,?_,(div_lt_one hw).mpr hu,hq.le,?_⟩
    · exact (le_div_iff₀ hw).mpr (by linarith only [hlo])
    · rw [mul_sub, mul_one, hq]
      linarith only [hhi]

private theorem total_scale {X : ℕ} (hx : X = 3 ^ 11315) :
    (2 : ℝ) ^ 16169 ≤ exp (0.9016 * log X) := by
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
    2 ^ 16157 ≤ c := by
  have hr : 0.30 ≤ crossingCap X * (c : ℝ) := by linarith only [spend hx,h]
  rw [crossingCap, div_mul_eq_mul_div, le_div_iff₀ (exp_pos _)] at hr
  have ht := total_scale hx
  rw [show 16169 = 16157 + 12 by decide, pow_add] at ht
  have hn : (2 : ℝ) ^ 16157 ≤ (c : ℝ) :=
    ratio_bound (pow_pos (by norm_num : (0 : ℝ) < 2) 16157) ht hr
  exact_mod_cast hn

/-- Every forward shortcut path contains at most one of the selected units. -/
theorem leaf_count (h : PrincipalTable) :
    ∃ A : Finset ℕ, 2 ^ 16157 ≤ A.card ∧
      (∀ x ∈ A, x < 3 ^ 11315 ∧ 3 ^ 11315 ≤ 4 * x ∧ ¬3 ∣ x ∧
        ∃ j ≤ 627690, ∃ E, Trace 5 x j E) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z i j, tmap^[i] z = x → tmap^[j] z = y → x = y := by
  obtain ⟨v,hv⟩ := h
  have hx : 5 < 3 ^ 11315 := lt_of_lt_of_le (by decide : 5 < 3 ^ 2)
    (Nat.pow_le_pow_right (by decide) (by decide))
  obtain ⟨A,ha,hb,hc⟩ := cut_bound (hv.cap (Nat.zero_lt_of_lt hx)) hx 627690
  have ht := headcount (c := A.card) rfl (by simpa only [Nat.cast_ofNat] using hc)
  exact ⟨A,ht,ha,hb⟩

end CollatzLocal.Narrow.NewTree
end
