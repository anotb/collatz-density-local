module
public import FanExpectation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Two nonnegative moments pay for excluded histories at fixed length and arbitrary lifts. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


variable {q p f : Kernel} {W : ℕ → ℝ} {B : Finset ℕ}
  {x t m k F : ℕ}

def keep (x m k : ℕ) (B : Finset ℕ) (w : List Bool) : Prop :=
  good x w ∧ rank w ≤ k ∧ walk x w % 3^m ∉ B

def weight (t : ℕ) (w : List Bool) : ℝ := 3^(rank w) / 2^t

def gain (x t m k : ℕ) (B : Finset ℕ) : ℝ :=
  ∑ w ∈ (words t).filter (keep x m k B), weight t w

structure RootBound (p f : Kernel) (r : ℕ) : Prop where
  nn : ∀ x e, x%3 ≠ 0 → legal x e → 0 ≤ f x e
  cover : ∀ x e, x%3 ≠ 0 → legal x e → p x e ≤ (f x e)^r

theorem RootBound.path {r : ℕ} (hf : RootBound p f r) (h : Flow q W p)
    {w : List Bool} (hx : x%3 ≠ 0) (hw : good x w) :
    0 ≤ edgeProduct f x w ∧ edgeProduct p x w ≤ (edgeProduct f x w)^r := by
  induction w generalizing x with
  | nil => simp [edgeProduct]
  | cons e w ih =>
    obtain ⟨hn,hu⟩ := ih (next_unit hx hw.1) hw.2
    have hf' := hf.nn _ _ hx hw.1
    simp only [edgeProduct,mul_pow]
    exact ⟨mul_nonneg hf' hn,
      mul_le_mul (hf.cover _ _ hx hw.1) hu (h.product_pos (next_unit hx hw.1) hw.2).le
        (pow_nonneg hf' _)⟩

private theorem charged {r : ℕ} {a θ U : ℝ}
    (h : Flow q W p) (hf : RootBound p f r) (hx : x%3 ≠ 0)
    (hW : ∀ y, y%3 ≠ 0 → W y / W x ≤ 2)
    (ha : 1 ≤ a) (hθ : 0 < θ) (hU : 2*2^t * θ^r ≤ U)
    (w : List Bool) :
    prob q x w * miss m B (x,w) ≤
      prob q x w * ((1/a^(k+1)) * a^(rank w) + (1/θ)*edgeProduct f x w) +
      (if keep x m k B w then weight t w * U else 0) := by
  have hU' : 0 ≤ U := le_trans (by positivity) hU
  have hh : 0 ≤ if keep x m k B w then weight t w * U else 0 := by
    split
    · unfold weight
      positivity
    · exact le_rfl
  rcases (prob_nn h.toFair x w).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul,zero_add]
    exact hh
  have hw := prob_good h.toFair _ _ hp
  have ha' : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨hn,hc⟩ := hf.path h hx hw
  have hs : 0 ≤ (1/a^(k+1)) * a^(rank w) := by positivity
  have ht : 0 ≤ (1/θ)*edgeProduct f x w := by positivity
  by_cases hb : walk x w % 3^m ∈ B
  · have hE : fit m B (x,w) := hb
    rw [miss,ite_eq_left hE,mul_zero]
    exact add_nonneg (mul_nonneg hp.le (add_nonneg hs ht)) hh
  have hE : ¬ fit m B (x,w) := hb
  rw [miss,ite_eq_right hE]
  by_cases hk : k < rank w
  · have hu : 1 ≤ (1/a^(k+1)) * a^(rank w) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ ha hk
    exact le_trans (mul_le_mul_of_nonneg_left (hu.trans (le_add_of_nonneg_right ht)) hp.le)
      (le_add_of_nonneg_right hh)
  rcases le_total θ (edgeProduct f x w) with hl|hl
  · have hu : 1 ≤ (1/θ)*edgeProduct f x w := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ hθ,one_mul]
      exact hl
    exact le_trans (mul_le_mul_of_nonneg_left (hu.trans (le_add_of_nonneg_left hs)) hp.le)
      (le_add_of_nonneg_right hh)
  rw [ite_eq_left (show keep x m k B w from ⟨hw,le_of_not_gt hk,hb⟩),mul_one]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hp.le (add_nonneg hs ht)))
  rw [h.path hx hw]
  calc
    _ ≤ (3:ℝ)^rank w * 2 * θ^r :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hW _ (walk_unit hx hw)) (by positivity))
        (hc.trans (pow_le_pow_left₀ hn hl r)) (h.product_pos hx hw).le (by positivity)
    _ = weight t w * (2*2^t * θ^r) := by unfold weight; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hU (by unfold weight; positivity)

theorem miss_le {r : ℕ} {a θ U : ℝ}
    (h : Flow q W p) (hf : RootBound p f r) (hx : x%3 ≠ 0)
    (hW : ∀ y, y%3 ≠ 0 → W y / W x ≤ 2)
    (ha : 1 ≤ a) (hθ : 0 < θ) (hU : 2*2^t * θ^r ≤ U) :
    mean q x t (fun w => miss m B (x,w)) ≤
    1/a^(k+1)*mean q x t (fun w => a^(rank w)) +
      (1/θ)*mean q x t (edgeProduct f x) + gain x t m k B * U := by
  have hsum := sum_le_sum (s:=words t) (fun u _ =>
    charged (m:=m) (k:=k) (B:=B) h hf hx hW ha hθ hU u)
  have hgain : (∑ w ∈ words t, if keep x m k B w then weight t w * U else 0) =
      gain x t m k B * U := by rw [gain,← sum_filter,sum_mul]
  rw [sum_add_distrib,hgain] at hsum
  rw [← expected_mul, ← expected_mul, ← expected_add]
  exact hsum

theorem failed_miss {r : ℕ} {a θ U K L : ℝ}
    (h : Flow q W p) (hf : RootBound p f r) (hx : x%3 ≠ 0)
    (hW : ∀ y, y%3 ≠ 0 → W y / W x ≤ 2)
    (ha : 1 ≤ a) (hθ : 0 < θ) (hU : 2*2^t * θ^r ≤ U)
    (hk : mean q x t (fun w => a^(rank w)) ≤ K)
    (hl : mean q x t (edgeProduct f x) ≤ L)
    (hg : gain x t m k B ≤ 1/2^F) :
    mean q x t (fun w => miss m B (x,w)) ≤ K/a^(k+1) + L/θ + U/2^F := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hU' : 0 ≤ U := le_trans (by positivity) hU
  refine (miss_le (m:=m) (k:=k) (B:=B) h hf hx hW ha hθ hU).trans ?_
  rw [one_div,inv_mul_eq_div,one_div,inv_mul_eq_div,show U/2^F = 1/2^F*U by ring]
  exact add_le_add (add_le_add
    (div_le_div_of_nonneg_right hk (by positivity))
    (div_le_div_of_nonneg_right hl hθ.le))
    (mul_le_mul_of_nonneg_right hg hU')

#print axioms RootBound.path
#print axioms failed_miss
end CollatzLocal.TritCube.Path.Fan
end
end
