module

public import Level.Count.Forecast.NativeMesh
public import Level.Count.Forecast.NativePrice
public import Level.Count.Forecast.NativeBound

/-!
# Verifying the two transformed arguments

The recorded starting cell is only a suggestion. The verifier checks
its left endpoint and walks forward through at most two or four cells.
If coverage fails, the fallback bounds are zero and one.
-/

@[expose] public section
namespace CollatzLocal.Narrow.NativeGrid

variable {D : Data} {i k : ℕ} {y : ℝ}

def Encloses (D : Data) (y : ℝ) (a : ℕ × ℕ) : Prop :=
  (a.1 : ℝ) / 2^60 ≤ panels D (f D) y ∧ panels D (h D) y ≤ (a.2 : ℝ) / 2^60

theorem Encloses.weaken {a b : ℕ × ℕ} (ha : Encloses D y a)
    (h1 : b.1 ≤ a.1) (h2 : a.2 ≤ b.2) : Encloses D y b :=
  ⟨(div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)).trans ha.1,
    ha.2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h2) (by positivity))⟩

theorem Verified.exterior (ok : Verified D) (hy : y < 0 ∨ 8192 ≤ y) :
    Encloses D y (0,0) := by
  unfold Encloses
  rw [ok.outside (f D) hy, ok.outside (h D) hy]
  norm_num

theorem Verified.loose (ok : Verified D) (y : ℝ) : Encloses D y (0,2^60) := by
  by_cases hy : y < 0 ∨ 8192 ≤ y
  · exact (ok.exterior hy).weaken le_rfl (Nat.zero_le _)
  push Not at hy
  obtain ⟨i,hi,hl,hr⟩ := ok.locate hy.1 hy.2
  unfold Encloses
  rw [ok.panel _ hi hl hr, ok.panel _ hi hl hr]
  have hb : h D i ≤ 2^60 := (Nat.mod_lt _ (by positivity : 0 < 2^60)).le
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.zero_le (f D i))) (by positivity),
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)⟩

theorem Verified.scan_bounds (ok : Verified D) (r high n : ℕ) (_hr : 0 < r)
    (hk : k ≤ size) (hy : node D k ≤ y) (hu : (32768 : ℝ) * r * y < high) :
    Encloses D y (scan D r high k n) := by
  induction n generalizing k with
  | zero => rw [scan]; exact ok.loose _
  | succ n ih =>
    rw [scan]
    by_cases he : size ≤ k
    · rw [ite_eq_left he]
      rw [show k = size by omega, ok.final] at hy
      exact ok.exterior (Or.inr hy)
    rw [ite_eq_right he]
    have hk' : k < size := Nat.lt_of_not_ge he
    have here (hnext : y < node D (k+1)) : Encloses D y (f D k, h D k) := by
      unfold Encloses
      rw [ok.panel _ hk' hy hnext, ok.panel _ hk' hy hnext]
      exact ⟨le_rfl,le_rfl⟩
    by_cases hh : high ≤ r * x D (k+1)
    · rw [ite_eq_left hh]
      apply here
      have hcast : (high : ℝ) ≤ r * (x D (k+1) : ℝ) := by exact_mod_cast hh
      rw [node, lt_div_iff₀ (by norm_num)]
      refine lt_of_mul_lt_mul_left ?_ (show (0 : ℝ) ≤ r from Nat.cast_nonneg _)
      linarith only [hu,hcast]
    rw [ite_eq_right hh]
    rcases lt_or_ge y (node D (k+1)) with h0 | h0
    · exact (here h0).weaken (min_le_left _ _) (le_max_left _ _)
    · exact (ih hk' h0).weaken (min_le_right _ _) (le_max_right _ _)

theorem Verified.box_bounds (ok : Verified D) (k r b n : ℕ) (hr : 0 < r)
    (hl : node D i ≤ y) (hu : y < node D (i + 1)) :
    Encloses D ((2*y - (b : ℝ)/32768)/r) (box D i k r b n) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [node, div_le_iff₀ (by norm_num)] at hl
  rw [node, lt_div_iff₀ (by norm_num)] at hu
  unfold box
  split
  · next htop =>
      have hh : 2 * (x D (i+1) : ℝ) ≤ b := by exact_mod_cast htop
      apply ok.exterior
      left
      refine div_neg_of_neg_of_pos ?_ hr'
      linarith only [hu,hh]
  · next htop =>
      split
      · next hstart =>
          apply ok.scan_bounds _ _ _ hr hstart.1
          · have hh : (b : ℝ) + r * (x D k : ℝ) ≤ 2 * (x D i : ℝ) := by
              exact_mod_cast hstart.2
            rw [node, le_div_iff₀ hr']
            linarith only [hl,hh]
          · rw [Nat.cast_sub (not_le.mp htop).le, Nat.cast_mul, Nat.cast_ofNat]
            have he : (32768:ℝ)*r*((2*y-b/32768)/r) = 32768*(2*y-b/32768) := by
              field_simp
            rw [he]
            linarith only [hu]
      · exact ok.loose _

noncomputable def Verified.tables (ok : Verified D) : NativeTables where
  F := fun y => 563/1000 * panels D (f D) y
  H := fun y => 425/1000 * panels D (h D) y
  z := 497/500
  s := 109/100
  d := 10000000/9966654
  e := 10000000/10451048
  hz := by norm_num
  hs := by norm_num
  hd := by norm_num
  he := by norm_num
  intF := fun a b => (panels_int D _ a b).const_mul _
  intH := fun a b => (panels_int D _ a b).const_mul _
  outside := by
    intro y hy
    rw [ok.outside _ hy, ok.outside _ hy, mul_zero, mul_zero]
    exact ⟨rfl,rfl⟩
  lower := by
    intro y hz hy
    obtain ⟨i,hi,hl,hu⟩ := ok.locate hz hy
    have ha := (ok.box_bounds (p D i) 1 0 2 (by decide) hl hu).1
    have hb := (ok.box_bounds (q D i) 3 32768 4 (by decide) hl hu).1
    norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_div,sub_zero,div_one,
      div_self (by norm_num : (32768 : ℝ) ≠ 0)] at ha hb
    have he : 9966654 * 1500 * (f D i : ℝ) ≤ 10000000 *
        (1500 * ((box D i (p D i) 1 0 2).1 : ℝ) + 497 * ((box D i (q D i) 3 32768 4).1 : ℝ)) := by
      exact_mod_cast (ok.spec hi).2.2.1
    rw [ok.panel _ hi hl hu, height]
    linarith only [he,ha,hb]
  upper := by
    intro y hz hy
    obtain ⟨i,hi,hl,hu⟩ := ok.locate hz hy
    have ha := (ok.box_bounds (p D i) 1 0 2 (by decide) hl hu).2
    have hb := (ok.box_bounds (q D i) 3 32768 4 (by decide) hl hu).2
    norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_div,sub_zero,div_one,
      div_self (by norm_num : (32768 : ℝ) ≠ 0)] at ha hb
    have he : 10000000 * (300 * ((box D i (p D i) 1 0 2).2 : ℝ) +
        109 * ((box D i (q D i) 3 32768 4).2 : ℝ)) ≤ 10451048 * 300 * (h D i : ℝ) := by
      exact_mod_cast (ok.spec hi).2.2.2.1
    rw [ok.panel _ hi hl hu, height]
    linarith only [he,ha,hb]

end CollatzLocal.Narrow.NativeGrid
end

/-!
# A two-term upper bound for the clipped integral

Divide the first profile into two nonnegative parts. One part pays half
the second rate and the other pays three halves. Their integrals are
fixed, so every stopping count uses the same two numbers.
-/

@[expose] public section
namespace CollatzLocal.Narrow.NativeGrid

open MeasureTheory

variable {D : Data} {i : ℕ}

theorem Verified.split_point (ok : Verified D) (y : ℝ) :
    0 ≤ panels D (low D) y ∧ panels D (low D) y ≤ 2 * panels D (f D) y ∧
    3 * panels D (f D) y ≤ 2 * panels D (h D) y + panels D (low D) y := by
  by_cases hy : y < 0 ∨ 8192 ≤ y
  · rw [ok.outside _ hy, ok.outside _ hy, ok.outside _ hy]
    norm_num
  push Not at hy
  obtain ⟨i,hi,hl,hr⟩ := ok.locate hy.1 hy.2
  rw [ok.panel _ hi hl hr, ok.panel _ hi hl hr, ok.panel _ hi hl hr]
  have h0 := (ok.spec hi).2.1
  have h1 : low D i ≤ 2 * f D i := by unfold low; omega
  have h2 : 3 * f D i ≤ 2 * h D i + low D i := by unfold low; omega
  have h3 : (low D i : ℝ) ≤ 2 * (f D i : ℝ) := by exact_mod_cast h1
  have h4 : 3 * (f D i : ℝ) ≤ 2 * (h D i : ℝ) + low D i := by exact_mod_cast h2
  unfold height
  exact ⟨by positivity, by linarith only [h3], by linarith only [h4]⟩

theorem Verified.signed_eq (ok : Verified D) (j t : ℕ) (y : ℝ) :
    ok.tables.signed j t y =
      posR j t * panels D (f D) y - negR j t * panels D (h D) y := by
  unfold NativeTables.signed posR negR
  dsimp only [Verified.tables]
  ring

private theorem clipped {a b F H L : ℝ} (hb : 0 ≤ b)
    (hp : 0 ≤ L ∧ L ≤ 2 * F ∧ 3 * F ≤ 2 * H + L) :
    max 0 (a*F - b*H) ≤
      (max 0 (2*a-b)/4) * L + (max 0 (2*a-3*b)/4) * (2*F-L) := by
  have h1 := hp.1
  have h2 := sub_nonneg.mpr hp.2.1
  have h3 := mul_le_mul_of_nonneg_left hp.2.2 hb
  refine max_le (by positivity) ?_
  have h4 := mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) (2*a-b)) h1
  have h5 := mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) (2*a-3*b)) h2
  linarith only [h3,h4,h5]

theorem Verified.prices (ok : Verified D) (j t : ℕ) :
    ok.tables.charge j t 0 8192 ≤ costR j t := by
  let a := max 0 (2 * posR j t - negR j t) / 4
  let b := max 0 (2 * posR j t - 3 * negR j t) / 4
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hf := panels_int D (f D) 0 8192
  have hl := panels_int D (low D) 0 8192
  have hg := (hf.const_mul 2).sub hl
  have hm := intervalIntegral.integral_mono (by norm_num : (0 : ℝ) ≤ 8192)
    (ok.tables.integrable j t 0 8192) ((hl.const_mul a).add (hg.const_mul b))
    (fun y => by
      rw [NativeTables.density, ok.signed_eq]
      exact clipped (by unfold negR; positivity) (ok.split_point y))
  refine hm.trans ?_
  rw [intervalIntegral.integral_add (hl.const_mul a) (hg.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hf.const_mul 2) hl, intervalIntegral.integral_const_mul]
  have hF := ok.primF.integral ok (le_refl size)
  have hL := ok.primLow.integral ok (le_refl size)
  rw [ok.final] at hF hL
  rw [hF,hL]
  have hl0 : 1000 * (w D size : ℝ) ≤ 512 * (2 : ℝ)^76 := by
    exact_mod_cast ok.outer_spec.2.2.2.2.2.2.2.1
  have hh0 : 1000 * (2 * u D size : ℕ) ≤ 489 * 2^76 + 1000 * w D size := by
    have := ok.outer_spec.2.2.2.2.2.2.2.2
    omega
  have hh1 : 1000 * (2 * (u D size : ℝ)) ≤ 489 * 2^76 + 1000 * (w D size : ℝ) := by
    exact_mod_cast hh0
  have hlow : (w D size : ℝ) / 2^75 ≤ 2 * 512 / 1000 := by linarith only [hl0]
  have hhigh : 2 * ((u D size : ℝ) / 2^75) - (w D size : ℝ)/2^75 ≤ 2 * 489 / 1000 := by
    linarith only [hh1]
  refine (add_le_add (mul_le_mul_of_nonneg_left hlow ha)
    (mul_le_mul_of_nonneg_left hhigh hb)).trans_eq ?_
  unfold a b costR
  ring

theorem Verified.ready (ok : Verified D) : NativeReady ok.tables where
  cap := fun j hl hr => (ok.prices _ _).trans (terminal_cost hl hr)
  last := by
    intro t ht y
    have hs := ok.split_point y
    have hf : 0 ≤ panels D (f D) y := by linarith only [hs.1,hs.2.1]
    have hh : panels D (f D) y ≤ 2 * panels D (h D) y := by linarith only [hs.2.1,hs.2.2]
    have h1 := mul_le_mul_of_nonneg_right (exhausted ht) hf
    have h2 := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ negR 400 t by unfold negR; positivity)
    rw [NativeTables.density,ok.signed_eq,max_eq_left]
    linarith only [h1,h2]

end CollatzLocal.Narrow.NativeGrid
end
