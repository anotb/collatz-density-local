module

public import Level.Descent.Thresholds.JointLedger
public import Level.Descent.Thresholds.Table
public import Level.Descent.Thresholds.Calendar
public import Level.Descent.Thresholds.Affine

/-!
# A smaller fixed ceiling

We charge the small contributions along an incoming path to its endpoint.
The large contributions are instead charged to distinct earlier states.
Only the aggregate charge uses the ballot estimate.
-/

@[expose] public section
namespace CollatzLocal.Descent.Record
open CollatzPosDens.Level.FixedTime CollatzLocal.Rival CollatzLocal.Slide
open Finset

theorem charged_fraction {R : ℕ} {v A : ℝ}
    (hr : R ≤ 640) (hv : v ≤ 1) (hb : BandCost (fun x => ¬Enters R x) A)
    (h : A + 1.197 < 4315.2 * (1 - v)) : Fraction R v := by
  have hf := stable_enters hr
  obtain ⟨q,ht⟩ := stable_density hf.neg
  refine ⟨1 - q,?_,lanes hf (complement_limit ht)⟩
  have hh := ledger_orthogonal hf.neg ht hb
  by_contra! hc
  have hq : 0 ≤ q := by linarith only [hc,hv]
  linarith only [hc,hh,h,mul_le_mul_of_nonneg_right kappa_strict.le hq]

theorem stock_386 : price 27 43 382 ≤ 1334494387 / 10 ^ 16 := by
  have hc : 2 * stock 27 43 382 * 10 ^ 16 ≤ 1334494387 * (2 * 27 - 43) * 2 ^ 382 := by
    rw [stock_eq (C := 2 ^ 394 - 1) (by decide) (by decide +kernel)]
    decide +kernel
  simpa only [Nat.cast_ofNat] using stock_price hc

theorem stock_565 : price 27 43 561 ≤ 2107033 / 10 ^ 16 := by
  have hc : 2 * stock 27 43 561 * 10 ^ 16 ≤ 2107033 * (2 * 27 - 43) * 2 ^ 561 := by
    rw [stock_eq (C := 2 ^ 573 - 1) (by decide) (by decide +kernel)]
    decide +kernel
  simpa only [Nat.cast_ofNat] using stock_price hc

noncomputable def cost (n : ℕ) : ℝ :=
  (Calendar.width (n + 4) : ℝ) * 48200 * (5 * (0.494 * price 27 43 n))

theorem sharper {n : ℕ} (hn : 16 ≤ n + 4) :
    BandCost (fun x => ¬ Enters (n + 4) x) (0.011 + cost n) := by
  intro S h
  refine Calendar.above_only (A := affinePrice) (Q := 5 * (0.494 * price 27 43 n))
    hn affine_nonneg (@pin_affine) (@affine_total n) ?_
  intro x hx
  obtain ⟨ho,hl,hu,hf⟩ := h x hx
  have h' (i) : 2 ^ (n + 4) ≤ advance x i := by
    by_contra! hm
    exact hf (visit_from (G := fun y => 0 < y ∧ y < 2 ^ (n + 4)) i
      ⟨0,stays_positive hl _,hm⟩)
  exact ⟨⟨ho,hl,hu,fun i => (show 128 ≤ 2 ^ (n + 4) from
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 7 ≤ n + 4 by omega)).trans (h' i)⟩,h'⟩

theorem ceiling {n : ℕ} {v : ℝ} (hn : 16 ≤ n + 4) (hu : n + 4 ≤ 640)
    (hv : v ≤ 1) (h : 1.208 + cost n < 4315.2 * (1 - v)) :
    Fraction (n + 4) v := by
  exact charged_fraction hu hv (sharper hn) (by linarith only [h])

theorem improved_386 : Fraction 386 (51405 / 100000) := by
  refine ceiling (n := 382) (by decide) (by decide) (by norm_num) ?_
  norm_num [cost, Calendar.width]
  linarith only [stock_386]

theorem improved_416 : Fraction 416 (840089 / 1000000) := by
  refine ceiling (n := 412) (by decide) (by decide) (by norm_num) ?_
  norm_num [cost, Calendar.width]
  linarith only [stock_416]

theorem improved_433 : Fraction 433 (913828 / 1000000) := by
  refine ceiling (n := 429) (by decide) (by decide) (by norm_num) ?_
  norm_num [cost, Calendar.width]
  linarith only [stock_433]

theorem improved_448 : Fraction 448 (95022 / 100000) := by
  refine ceiling (n := 444) (by decide) (by decide) (by norm_num) ?_
  norm_num [cost, Calendar.width]
  linarith only [stock_448]

theorem improved_480 : Fraction 480 (984304 / 1000000) := by
  refine ceiling (n := 476) (by decide) (by decide) (by norm_num) ?_
  norm_num [cost, Calendar.width]
  linarith only [stock_480]

theorem improved_512 : Fraction 512 (994877 / 1000000) := by
  refine ceiling (n := 508) (by decide) (by decide) (by norm_num) ?_
  norm_num [cost, Calendar.width]
  linarith only [stock_512]

theorem improved_565 : Fraction 565 (99901 / 100000) := by
  refine ceiling (n := 561) (by decide) (by decide) (by norm_num) ?_
  norm_num [cost, Calendar.width]
  linarith only [stock_565]

theorem improved_576 : Fraction 576 (999242 / 1000000) := by
  refine ceiling (n := 572) (by decide) (by decide) (by norm_num) ?_
  norm_num [cost, Calendar.width]
  linarith only [stock_576]

theorem improved_640 : Fraction 640 (999671 / 1000000) := by
  refine ceiling (n := 636) (by decide) (by decide) (by norm_num) ?_
  norm_num [cost, Calendar.width]
  linarith only [stock_640]

end CollatzLocal.Descent.Record
end
