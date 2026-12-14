module

public import Level.Count.Forecast.SuffixCheck

/-!
# Four scalar recurrences for the peak of a weighted row

For a fixed count, proceed to the right endpoint in each of the first
three pieces. In the last piece proceed to the left endpoint. The
geometric coefficient cancels between the weight and the upper bound.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Suffix
open Five.Swap

private theorem transport {a b c w v d p q : ℕ} (ha : 0 < a)
    (h₁ : a * w ≤ b * v) (h₂ : c * v ≤ q * d) (h₃ : b * q ≤ a * p) :
    c * w ≤ p * d := by
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    a * (c * w) = c * (a * w) := mul_left_comm _ _ _
    _ ≤ c * (b * v) := Nat.mul_le_mul_left _ h₁
    _ = b * (c * v) := mul_left_comm _ _ _
    _ ≤ b * (q * d) := Nat.mul_le_mul_left _ h₂
    _ = b * q * d := (mul_assoc _ _ _).symm
    _ ≤ a * p * d := Nat.mul_le_mul_right _ h₃
    _ = a * (p * d) := mul_assoc _ _ _

variable {M i z e r y l : ℕ}

private theorem at_end (h : anchor M i e y (extract z y))
    (he : offset M y + low M + l = e) (hl : l ≤ span M) :
    coeff M i l * weight (offset M y + low M + l) ≤ extract z y * 2 ^ M := by
  unfold anchor at h
  dsimp only at h
  have h' := h (by omega) (by omega)
  rw [show e - (offset M y + low M) = l by omega] at h'
  rwa [he]

private theorem backward (hg : Geometry M) (he : e ≤ 899) (hr : 0 < r)
    (hv : checkRange (backCheck M i e r z) 650 393 = true)
    (hl : l ≤ span M) (hy : 650 ≤ y)
    (ht : offset M y + low M + l ≤ e)
    (hs : ∀ t, offset M y + low M + l ≤ t → t < e → slope t = r) :
    coeff M i l * weight (offset M y + low M + l) ≤ extract z y * 2 ^ M := by
  have hm := hg.max
  have hleft := hg.left
  unfold offset at *
  generalize hd : e - (y - M / 2 + low M + l) = d
  induction d generalizing y with
  | zero =>
    have h := checkRange_sound hv hy (by omega)
    rw [backCheck, decide_eq_true_eq] at h
    exact at_end h.1 (by unfold offset; omega) hl
  | succ d ih =>
    have h := checkRange_sound hv hy (by omega)
    rw [backCheck, decide_eq_true_eq] at h
    have H := ih (y := y + 1) (by omega) (by omega)
      (fun t ht' hte => hs t (by omega) hte) (by omega)
    have h1 := (price_checked (t := y - M / 2 + low M + l) (by omega)).2.2.2.1
      (by omega) (by omega)
    rw [hs _ le_rfl (by omega),
      show y - M / 2 + low M + l + 1 = y + 1 - M / 2 + low M + l by omega] at h1
    exact transport hr h1 H (h.2 (by omega))

set_option maxRecDepth 4096 in
private theorem forward (hg : Geometry M)
    (hv : checkRange (frontCheck M i z) 650 271 = true)
    (hl : l ≤ span M) (hy : y ≤ 920)
    (ht : 900 ≤ offset M y + low M + l) :
    coeff M i l * weight (offset M y + low M + l) ≤ extract z y * 2 ^ M := by
  have hm := hg.max
  have hright := hg.right
  unfold offset at *
  generalize hd : y - M / 2 + low M + l - 900 = d
  induction d generalizing y with
  | zero =>
    have h := checkRange_sound (n := y) hv (by omega) (by omega)
    rw [frontCheck, decide_eq_true_eq] at h
    exact at_end h.1 (by unfold offset; omega) hl
  | succ d ih =>
    have h := checkRange_sound (n := y) hv (by omega) (by omega)
    rw [frontCheck, decide_eq_true_eq] at h
    have hd' : y - 1 - M / 2 + low M + l - 900 = d := by
      clear * - hm hright hl hy ht hd
      omega
    have H := ih (y := y - 1) (by omega) (by omega) hd'
    have h1 := (price_checked (t := y - 1 - M / 2 + low M + l) (by omega)).2.2.2.2
      (by omega) (by omega)
    rw [show y - 1 - M / 2 + low M + l + 1 = y - M / 2 + low M + l by omega] at h1
    exact transport (by decide : 0 < (2000 : ℕ)) h1 H (h.2 (by omega))

theorem peak_bound {p : ℕ → ℕ} (hg : Geometry M) (hv : maxCheck M i p = true)
    (hl : l ≤ span M) (hy : 650 ≤ y) (hy' : y ≤ 920) :
    coeff M i l * weight (offset M y + low M + l) ≤ peak p y * 2 ^ M := by
  simp only [maxCheck, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := hv
  rw [peak]
  rcases le_or_gt (offset M y + low M + l) 824 with h | h
  · exact (backward hg (by decide) (by decide) ha hl hy h
      (fun t _ hu => by rw [slope, ite_eq_left hu])).trans
        (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_left _ _)))
  rcases le_or_gt (offset M y + low M + l) 894 with h' | h'
  · exact (backward hg (by decide) (by decide) hb hl hy h'
      (fun t ht hu => by rw [slope, ite_eq_right (by omega : ¬ t < 824), ite_eq_left hu])).trans
        (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_left _ _)))
  rcases le_or_gt (offset M y + low M + l) 899 with h'' | h''
  · exact (backward hg (by decide) (by decide) hc hl hy h''
      (fun t ht _ => by
        rw [slope, ite_eq_right (by omega : ¬ t < 824), ite_eq_right (by omega : ¬ t < 894)])).trans
        (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _)))
  exact (forward hg hd hl hy' (by omega)).trans
    (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _)))

end CollatzLocal.Narrow.Suffix
end

/-!
# Weighted absolute moments of the signed count coefficients

The first and second moments use the same integer multiplier, with
the coefficients and packed weights squared in the second calculation.
A geometric peak is needed only for the three lowest Walsh degrees.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Suffix
open Finset Orbit Delayed Five FourRoute.Harper Polynomial

variable {M n x y i j v : ℕ} {r : Record}

private theorem choose_eq (h : j ≤ M) : choose M j = M.choose j := by
  simp [choose, signed, ← Nat.choose_eq_factorial_div_factorial h]

private theorem moment_eq (hj : low M + j ≤ M) : moment M j = ball M (low M + j) := by
  rw [moment, acc_eq, ball]
  refine sum_congr rfl fun l hl => choose_eq ?_
  rw [mem_range] at hl
  omega

private theorem kernel_eq (hg : Geometry M) (hi : i < 16) (hj : j ≤ span M) :
    |kernel M i (low M + j)| = (coeff M i j : ℝ) / 2 ^ M := by
  have hm := hg.min
  have hlast := hg.last
  have h₁ := signed_eq (M := M) (i := i + 1) (l := low M + j) (by omega) (by omega)
  rw [Kraw.K, Kraw.row] at h₁
  rw [kernel, Five.Tilt.D, mul_comm ((1 - X : ℝ[X]) ^ (i + 1)), ← h₁,
    show 2 * ((2 : ℝ) ^ M)⁻¹ * signed M (i + 1) (low M + j) / 2 =
      (signed M (i + 1) (low M + j) : ℝ) / 2 ^ M by ring,
    abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ M), coeff]
  simp

private theorem part_bound (M a : ℕ) (ht : x ≤ 1186) :
    (a : ℝ) / 2 ^ M * price x ≤ ((a * weight x : ℕ) : ℝ) / 2 ^ (M + 88) := by
  refine (mul_le_mul_of_nonneg_left (price_bound ht)
    (by positivity : 0 ≤ (a : ℝ) / 2 ^ M)).trans_eq ?_
  rw [div_mul_div_comm, Nat.cast_mul, pow_add]

private theorem sum_bound {f : ℕ → ℕ} (hf : safe f n) (hx : x + n ≤ 1186) (M : ℕ) :
    (∑ l ∈ range (n + 1), (f l : ℝ) / 2 ^ M * price (x + l)) ≤
      (corr prices f n x : ℝ) / 2 ^ (M + 88) := by
  have hw (l : ℕ) (hl : l ≤ n) : digit prices (x + l) < 2 ^ 192 :=
    lt_of_lt_of_le (price_checked (t := x + l) (by omega)).2.1
      (Nat.pow_le_pow_right (by decide) (by decide))
  refine (sum_le_sum fun l hl => part_bound M (f l)
    (show x + l ≤ 1186 by rw [mem_range] at hl; omega)).trans ?_
  rw [← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (corr_bound hw hf)) (by positivity)

private theorem square_bound {f : ℕ → ℕ} (hf : safe (fun l => f l ^ 2) n)
    (hx : x + n ≤ 1186) (M : ℕ) :
    (∑ l ∈ range (n + 1), ((f l : ℝ) / 2 ^ M * price (x + l)) ^ 2) ≤
      (corr squares (fun l => f l ^ 2) n x : ℝ) / (2 ^ (M + 88)) ^ 2 := by
  have hw (l : ℕ) (hl : l ≤ n) : digit squares (x + l) < 2 ^ 192 := square_small (by omega)
  have hu (l : ℕ) (hl : l ∈ range (n + 1)) :
      ((f l:ℝ) / 2 ^ M * price (x + l)) ^ 2 ≤
        ((f l ^ 2 * digit squares (x + l) : ℕ) : ℝ) / (2 ^ (M + 88)) ^ 2 := by
    rw [mem_range] at hl
    have hpos := (price_pos (x + l)).le
    refine (pow_le_pow_left₀ (by positivity)
      (part_bound M (f l) (by omega : x + l ≤ 1186)) 2).trans_eq ?_
    simp only [div_pow, (price_checked (t := x + l) (by omega)).2.2.1,
      Nat.cast_mul, Nat.cast_pow, mul_pow]
  refine (sum_le_sum hu).trans ?_
  rw [← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (corr_bound hw hf)) (by positivity)

private theorem scale_bound {a : ℕ} (h : a ≤ v * 2 ^ (M + 16)) :
    (a : ℝ) / 2 ^ (M + 88) ≤ (v : ℝ) / 2 ^ 72 := by
  rw [show M + 88=M + 16 + 72 by omega, pow_add, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (by exact_mod_cast h)) (by positivity)

theorem tail_bound (hg : Geometry M) (hy : y ≤ 920)
    (hs : safe (outside M) M)
    (hc : corr prices (outside M) M (offset M y) ≤ v * 2 ^ (M + 16)) :
    (∑ l ∈ range (M + 1), if low M ≤ l ∧ l ≤ low M + span M then 0
      else Swap.p M l * price (offset M y + l)) ≤ (v : ℝ) / 2 ^ 72 := by
  have hm := hg.max
  have hx : offset M y + M ≤ 1186 := by unfold offset; omega
  refine le_trans ?_ ((sum_bound hs hx M).trans (scale_bound hc))
  refine le_of_eq (sum_congr rfl fun l hl => ?_)
  rw [outside, choose_eq (mem_range_succ_iff.mp hl), Swap.p]
  split <;> simp

theorem drift_bound (hg : Geometry M) (hy : y ≤ 920)
    (hs : safe (moment M) (span M))
    (hc : corr prices (moment M) (span M) (offset M y + low M) ≤ v * 2 ^ (M + 16)) :
    (∑ l ∈ range (span M + 1), (ball M (low M + l) : ℝ) / 2 ^ M *
      price (offset M y + low M + l)) ≤ (v : ℝ) / 2 ^ 72 := by
  have hm := hg.max
  have hh := hg.last
  have hx : offset M y + low M + span M ≤ 1186 := by unfold offset; omega
  refine le_trans ?_ ((sum_bound hs hx M).trans (scale_bound hc))
  refine le_of_eq (sum_congr rfl fun l hl => ?_)
  rw [mem_range] at hl
  rw [moment_eq (by omega : low M + l ≤ M)]

noncomputable def S (M i y : ℕ) := (first M i y : ℝ) / 2 ^ (M + 88)
noncomputable def Q (M i y : ℕ) := (second M i y : ℝ) / (2 ^ (M + 88)) ^ 2
noncomputable def T (M i y : ℕ) (r : Record) :=
  if i < 3 then (peak (r.peak i) y : ℝ) / 2 ^ 88 else S M i y

private theorem unscale {a b : ℕ} (ha : a ≤ b * 2 ^ M) :
    (a : ℝ) / 2 ^ (M + 88) ≤ (b : ℝ) / 2 ^ 88 := by
  rw [pow_add, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
    (by exact_mod_cast ha)) (by positivity)

theorem moments (hg : Geometry M) (hi : i < 16) (h : laneCheck M i r = true)
    (hy : 650 ≤ y) (hy' : y ≤ 920) :
    let F := fun l => |kernel M i (low M + l)| * price (offset M y + low M + l)
    (∑ l ∈ range (span M + 1), F l) ≤ S M i y ∧
    (∑ l ∈ range (span M + 1), (F l) ^ 2) ≤ Q M i y ∧
    (∀ l ≤ span M, F l ≤ T M i y r) ∧
    upper M i y (extract (r.lane i) y) (r.peak i) := by
  rw [laneCheck, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hm := hg.max
  have hh := hg.last
  have hx : offset M y + low M + span M ≤ 1186 := by unfold offset; omega
  have hs : safe (coeff M i) (span M) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) h.1.1
    rw [acc_eq, acc_eq]
    exact sum_le_sum fun l _ => Nat.le_self_pow (by decide : 2 ≠ 0) _
  dsimp only
  have hS : (∑ l ∈ range (span M + 1),
      |kernel M i (low M + l)| * price (offset M y + low M + l)) ≤ S M i y := by
    refine le_trans ?_ (sum_bound hs hx M)
    refine le_of_eq (sum_congr rfl fun l hl => ?_)
    rw [kernel_eq hg hi (mem_range_succ_iff.mp hl)]
  refine ⟨hS, ?_, ?_, of_decide_eq_true (Swap.checkRange_sound h.2 hy (by omega))⟩
  · refine le_trans ?_ (square_bound (f := coeff M i) h.1.1 hx M)
    refine le_of_eq (sum_congr rfl fun l hl => ?_)
    rw [kernel_eq hg hi (mem_range_succ_iff.mp hl)]
  intro l hl
  rw [T]
  split
  next hlt =>
    have hv : maxCheck M i (r.peak i) = true := by simpa only [ite_eq_left hlt] using h.1.2
    rw [kernel_eq hg hi hl]
    refine (part_bound M _ (by omega : offset M y + low M + l ≤ 1186)).trans ?_
    exact unscale (peak_bound hg hv hl hy hy')
  refine le_trans ?_ hS
  exact single_le_sum
    (f := fun j => |kernel M i (low M + j)| * price (offset M y + low M + j))
    (fun _ _ => mul_nonneg (abs_nonneg _) (price_pos _).le) (mem_range_succ_iff.mpr hl)

end CollatzLocal.Narrow.Suffix
end

/-! From the integer comparisons to the bound for one fixed suffix. -/

@[expose] public section
namespace CollatzLocal.Narrow.Suffix
open Finset Orbit Five.Swap Delayed

variable {M i y a b v : ℕ} {r : Record}

private theorem square_cast {E q : ℕ} (h : E * q ≤ 1000 * v ^ 2 * 2 ^ (2 * M + 32)) :
    √(((E : ℝ) / 1000) * ((q : ℝ) / (2 ^ (M + 88)) ^ 2)) ≤ (v : ℝ) / 2 ^ 72 := by
  have hu : (E : ℝ) * q ≤ 1000 * (v : ℝ) ^ 2 * 2 ^ (2 * M + 32) := by
    exact_mod_cast h
  have hp : 0 ≤ (v : ℝ) / 2 ^ 72 :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  rw [Real.sqrt_le_left hp, div_mul_div_comm, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ((2 : ℝ) ^ 72) ^ 2)).trans_eq ?_
  rw [show 2 * M + 32 = M + M + 32 by omega]
  simp only [pow_add]
  ring

private theorem energy_price
    (h : eNum i * second M i y ≤ 1000 * v ^ 2 * 2 ^ (2 * M + 32)) :
    √(energy i * Q M i y) ≤ (v : ℝ) / 2 ^ 72 := by
  rw [energy_eq, Q]
  exact square_cast h

private theorem linear_cast {f g : ℕ}
    (h : a * f + b * (g * 2 ^ M) ≤ 1000 * v * 2 ^ (M + 16)) :
    ((a : ℝ) / 1000) * ((f : ℝ) / 2 ^ (M + 88)) + ((b : ℝ) / 1000) * ((g : ℝ) / 2 ^ 88)
      ≤ (v : ℝ) / 2 ^ 72 := by
  have hu : (a : ℝ) * f + (b : ℝ) * (g * (2 : ℝ) ^ M) ≤ 1000 * (v : ℝ) * 2 ^ (M + 16) :=
    by exact_mod_cast h
  calc
    _ = ((a : ℝ) * f + (b : ℝ) * (g * (2 : ℝ) ^ M)) /
        (1000 * 2 ^ (M + 88)) := by rw [pow_add]; field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2 : ℝ) ^ 72)).trans_eq ?_
      rw [pow_add, pow_add]
      ring

private theorem peak_price (hi : i < 3)
    (h : a * first M i y + b * (peak (r.peak i) y * 2 ^ M) ≤ 1000 * v * 2 ^ (M + 16)) :
    ((a : ℝ) / 1000) * S M i y + ((b : ℝ) / 1000) * T M i y r ≤ (v : ℝ) / 2 ^ 72 := by
  rw [S, T, ite_eq_left hi]
  exact linear_cast h

private theorem swing_bound (h : upper M i y v (r.peak i)) :
    swing i (S M i y) (Q M i y) (T M i y r) ≤ (v : ℝ) / 2 ^ 72 := by
  rcases h with h | ⟨hi, h | h⟩
  · rw [swing]
    split
    · exact (min_le_left _ _).trans (energy_price h)
    exact energy_price h
  · rw [swing, ite_eq_left hi]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (peak_price hi h))
  rw [swing, ite_eq_left hi]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (peak_price hi h))

theorem from_record (H : SumsRule) (hm : Supported M) (hv : valid M r)
    (hy : 650 ≤ y) (hy' : y ≤ 920) :
    Fare M (offset M y) ((base M (offset M y) : ℝ) / 2 ^ 72)
      ((Suffix.drift M (offset M y) : ℝ) / 2 ^ 72) := by
  have hg := geometry hm
  have ht := hv.2
  rw [endCheck, Bool.and_eq_true, decide_eq_true_eq] at ht
  have hh := checkRange_sound ht.2 hy (by omega)
  rw [totalCheck] at hh
  rw [decide_eq_true_eq] at hh
  have moments' (j : ℕ) (hj : j < 16) := moments hg hj (hv.1 j hj) hy hy'
  refine H (S := fun j => S M j y) (Q := fun j => Q M j y) (T := fun j => T M j y r)
    hg.min hg.length hg.last (fun j hj => (moments' j hj).1)
    (fun j hj => (moments' j hj).2.1) (fun j hj => (moments' j hj).2.2.1)
    (drift_bound hg hy' ht.1.2 hh.2.1) ?_
  refine le_trans (add_le_add (sum_le_sum fun i hi =>
    swing_bound (r := r) (moments' i (mem_range.mp hi)).2.2.2)
      (tail_bound hg hy' ht.1.1 hh.1)) ?_
  rw [← sum_div, ← add_div, ← Nat.cast_sum, ← Nat.cast_add, ← acc_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh.2.2) (by positivity)

end CollatzLocal.Narrow.Suffix
end
