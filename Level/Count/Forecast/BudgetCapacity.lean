module

public import Level.Five.CapacityJoint
public import Level.Count.Forecast.BudgetPower
import Mathlib.Analysis.MeanInequalities

/-!
# From variable volume exponents to entropy gain

This is the layer argument of FourRoute.CapacityLayers and FourRoute.Capacity
with a variable exponent. The same proof applies to all terminal widths.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset Real FourRoute

variable {α : Type*} [Fintype α] {ρ : ℝ}

def PowerGrowth (R : α → α → Prop) (ρ : ℝ) : Prop :=
  ∀ A B : Finset α, (∀ x ∈ A, ∀ y, R x y → y ∈ B) →
    ((A.card : ℝ) / Fintype.card α) ^ ρ ≤ (B.card : ℝ) / Fintype.card α

private noncomputable def layerNorm (ρ : ℝ) (f : α → ℝ) : ℝ :=
  (∑ x, (f x) ^ ρ⁻¹) ^ ρ

private theorem layer_mono (hρ : 0 < ρ) {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) :
    layerNorm ρ f ≤ layerNorm ρ g := by
  apply rpow_le_rpow (sum_nonneg fun x _ => rpow_nonneg (hf x) _) _ hρ.le
  exact sum_le_sum fun x _ => rpow_le_rpow (hf x) (hfg x) (by positivity)

private theorem layer_add (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    layerNorm ρ (fun x => f x + g x) ≤ layerNorm ρ f + layerNorm ρ g := by
  have h := Lp_add_le_of_nonneg univ (f := f) (g := g)
    ((one_le_inv₀ hρ).mpr hρ₁) (fun x _ => hf x) (fun x _ => hg x)
  rw [one_div, inv_inv] at h
  exact h

private theorem layer_const (hρ : 0 < ρ) (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    layerNorm ρ (fun x => if 0 < f x then c else 0) =
      (#{x | 0 < f x} : ℝ) ^ ρ * c := by
  have hw (x : α) : (if 0 < f x then c else 0) ^ ρ⁻¹ =
      if 0 < f x then c ^ ρ⁻¹ else 0 := by
    split
    · rfl
    · exact zero_rpow (by positivity)
  unfold layerNorm
  simp_rw [hw]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_rpow (by positivity) (by positivity),
    ← rpow_mul hc, inv_mul_cancel₀ hρ.ne', rpow_one]

variable [Nonempty α] {R : α → α → Prop}

private theorem layer_support (he : PowerGrowth R ρ) {f g : α → ℝ}
    (hfg : ∀ x y, R x y → f x ≤ g y) :
    (#{x | 0 < f x} : ℝ) ^ ρ ≤
      (Fintype.card α : ℝ) ^ ρ * (#{y | 0 < g y} / (Fintype.card α : ℝ)) := by
  have h := he (univ.filter fun x => 0 < f x) (univ.filter fun y => 0 < g y)
    (fun x hx y hxy => mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hx).2.trans_le (hfg x y hxy)⟩)
  rw [div_rpow (by positivity) (by positivity), div_le_iff₀ (by positivity), mul_comm] at h
  exact h

private theorem layer_step (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (he : PowerGrowth R ρ)
    {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfg : ∀ x y, R x y → f x ≤ g y) {c : ℝ} (hc : 0 ≤ c) :
    layerNorm ρ f ≤ (Fintype.card α : ℝ) ^ ρ *
      (#{y | 0 < g y} / (Fintype.card α : ℝ)) * c + layerNorm ρ (fun x => max (f x - c) 0) := by
  let a := fun x => if 0 < f x then c else 0
  let b := fun x => max (f x - c) 0
  have ha (x) : 0 ≤ a x := by unfold a; split <;> first | exact hc | exact le_rfl
  have hb (x) : 0 ≤ b x := le_max_right _ _
  have hu (x) : f x ≤ a x + b x := by
    unfold a
    split
    · linarith only [show f x - c ≤ b x from le_max_left _ _]
    · linarith [hb x]
  refine (layer_mono hρ hf hu).trans ((layer_add hρ hρ₁ ha hb).trans (add_le_add_left ?_ _))
  rw [show layerNorm ρ a = _ from layer_const hρ f hc]
  exact mul_le_mul_of_nonneg_right (layer_support he hfg) hc

private theorem layer_bound (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hR : ∀ x, ∃ y, R x y) (he : PowerGrowth R ρ) (n : ℕ) :
    ∀ f g : α → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      (∀ x y, R x y → f x ≤ g y) → #{y | 0 < g y} ≤ n →
      layerNorm ρ f ≤ (Fintype.card α : ℝ) ^ ρ *
        ((∑ y, g y) / Fintype.card α) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f g hf hg hfg hn
    let B := univ.filter fun y => 0 < g y
    by_cases hB : B.Nonempty
    · obtain ⟨z, hz, hmin⟩ := exists_min_image B g hB
      let c := g z
      have hc : 0 < c := (mem_filter.mp hz).2
      let f' := fun x => max (f x - c) 0
      let g' := fun y => max (g y - c) 0
      have hlt : #{y | 0 < g' y} < B.card := by
        apply card_lt_card
        refine ssubset_def.mpr ⟨?_, ?_⟩
        · intro y hy
          have h : 0 < max (g y - c) 0 := (mem_filter.mp hy).2
          rw [lt_max_iff] at h
          exact mem_filter.mpr ⟨mem_univ _, by rcases h with h | h <;> linarith⟩
        · intro h
          have hh : 0 < g' z := (mem_filter.mp (h hz)).2
          simp [g', c] at hh
      have hs : ∑ y, g y = (B.card : ℝ) * c + ∑ y, g' y := by
        have hsplit (y) : g y = (if 0 < g y then c else 0) + g' y := by
          by_cases hy : 0 < g y
          · have hle : c ≤ g y := hmin y (mem_filter.mpr ⟨mem_univ _, hy⟩)
            rw [ite_eq_left hy, show g' y = g y - c from max_eq_left (sub_nonneg.mpr hle)]
            ring
          · have hzero := le_antisymm (le_of_not_gt hy) (hg y)
            simp [g', hzero, max_eq_right (neg_nonpos.mpr hc.le)]
        refine (sum_congr rfl (fun y _ => hsplit y)).trans ?_
        rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
      have hrec := ih _ (hlt.trans_le hn) f' g' (fun _ => le_max_right _ _)
        (fun _ => le_max_right _ _) (fun x y hxy =>
          max_le_max (sub_le_sub_right (hfg x y hxy) c) le_rfl) le_rfl
      refine (layer_step hρ hρ₁ he hf hfg hc.le).trans ((add_le_add_right hrec _).trans_eq ?_)
      rw [hs]
      unfold B
      ring
    · have hz (y) : g y = 0 := by
        refine le_antisymm (le_of_not_gt ?_) (hg y)
        exact fun hy => hB ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
      have hfz (x) : f x = 0 := by
        obtain ⟨y, hy⟩ := hR x
        exact le_antisymm ((hfg x y hy).trans_eq (hz y)) (hf x)
      simp [layerNorm, hfz, hz, zero_rpow (inv_ne_zero hρ.ne'),
        zero_rpow hρ.ne']

/-- If f at each input is bounded by all its neighbors' output masses,
its rescaled power is a subprobability law. -/
theorem PowerGrowth.power_sum (he : PowerGrowth R ρ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hR : ∀ x, ∃ y, R x y)
    {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hgs : ∑ y, g y = 1) (hfg : ∀ x y, R x y → f x ≤ g y) :
    ∑ x, ((Fintype.card α : ℝ) * f x) ^ ρ⁻¹ / Fintype.card α ≤ 1 := by
  let n := (Fintype.card α : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have ht := layer_bound hρ hρ₁ hR he _ (fun x => n * f x) (fun y => n * g y)
    (fun x => mul_nonneg hn.le (hf x)) (fun y => mul_nonneg hn.le (hg y))
    (fun x y h => mul_le_mul_of_nonneg_left (hfg x y h) hn.le) le_rfl
  have hnorm : layerNorm ρ (fun x => n * f x) ≤ n ^ ρ := by
    rw [← mul_sum, hgs, mul_one, div_self hn.ne', mul_one] at ht
    exact ht
  rw [← sum_div, div_le_one hn]
  exact (rpow_le_rpow_iff (sum_nonneg fun x _ => rpow_nonneg (mul_nonneg hn.le (hf x)) _)
    hn.le hρ).mp hnorm

variable {p q : α → ℝ} {T : α → α → ℝ}

private theorem power_cross (ρ : ℝ) {f : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hf : ∀ x, 0 < p x → 0 < f x) :
    ∑ x, -p x * log (((Fintype.card α : ℝ) * f x) ^ ρ⁻¹ / Fintype.card α) =
      ρ⁻¹ * (∑ x, -p x * log (f x)) - (ρ⁻¹ - 1) * log (Fintype.card α) := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  calc
    _ = ∑ x, (ρ⁻¹ * (-p x * log (f x)) -
        ((ρ⁻¹ - 1) * log (Fintype.card α)) * p x) := by
      refine sum_congr rfl fun x _ => ?_
      rcases (hp x).eq_or_lt with h | h
      · simp [← h]
      have hx := hf x h
      rw [log_div (by positivity) hn.ne', log_rpow (mul_pos hn hx), log_mul hn.ne' hx.ne']
      ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hs, mul_one]

/-- Every entropy-maximizing admissible output recovers at least 1 − ρ
of the input deficit from the uniform law. -/
theorem optimal_gain (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (ho : EntOptimal R p q) (ht : Transport R p q T)
    (hR : ∀ x, ∃ y, R x y) (he : PowerGrowth R ρ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    (1 - ρ) * (log (Fintype.card α) - ent p) ≤ ent q - ent p := by
  obtain ⟨f, hf, hpos, hmin, heq⟩ := ho.exists_minimum ht hR
  have hsum := he.power_sum hρ hρ₁ hR hf ht.output_nonneg (ht.output_sum hs) hmin
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hk := ent_le_cross hp hs (fun x => by have := hf x; positivity) hsum
    (fun x hx => by have := hpos x hx; positivity)
  rw [power_cross ρ hp hs hpos, ← ht.ent_eq_cross heq] at hk
  have hmul := mul_le_mul_of_nonneg_left hk hρ.le
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hρ.ne', ← mul_assoc, mul_sub ρ,
    mul_inv_cancel₀ hρ.ne', mul_one, one_mul] at hmul
  linarith only [hmul]

/-- An expanding move relation admits a randomized transition realizing
the entropy gain. The transition is given by its joint mass matrix. -/
theorem transport_power (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (R : α → α → Prop) (hR : ∀ x, ∃ y, R x y)
    (he : PowerGrowth R ρ) (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    ∃ (q : α → ℝ) (T : α → α → ℝ), Transport R p q T ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (1 - ρ) * (log (Fintype.card α) - ent p) ≤ ent q - ent p := by
  obtain ⟨q, T, ht, ho⟩ := exists_max_ent R hR p hp
  exact ⟨q, T, ht, ht.output_nonneg, ht.output_sum hs, optimal_gain hρ hρ₁ ho ht hR he hp hs⟩

variable {β : Type*} [Fintype β]

/-- A version of the entropy gain for a row of arbitrary nonnegative mass. -/
theorem transport_mass (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (R : α → α → Prop) (hR : ∀ x, ∃ y, R x y)
    (he : PowerGrowth R ρ) (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) :
    ∃ (q : α → ℝ) (T : α → α → ℝ), Transport R p q T ∧
      (∑ y, q y = ∑ x, p x) ∧
      (1 - ρ) * ((∑ x, p x) * log (Fintype.card α) +
        negMulLog (∑ x, p x) - ent p) ≤ ent q - ent p := by
  let m := ∑ x, p x
  have hm : 0 ≤ m := sum_nonneg fun i _ => hp i
  rcases hm.eq_or_lt with h | h
  · have hpz : p = fun _ => 0 := by
      funext x
      exact (sum_eq_zero_iff_of_nonneg (s := univ) (fun y _ => hp y)).mp h.symm x (mem_univ _)
    rw [hpz]
    refine ⟨fun _ => 0, fun _ _ => 0, ⟨fun _ _ => le_rfl, ?_, ?_, fun _ _ _ => rfl⟩,
      rfl, ?_⟩ <;> simp [ent]
  let p' := fun x => p x / m
  have h₀ : ∀ x, 0 ≤ p' x := fun x => div_nonneg (hp x) hm
  have h₁ : ∑ x, p' x = 1 := by
    unfold p'
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul]
    exact mul_inv_cancel₀ h.ne'
  obtain ⟨q, T, ht, _, hq, hg⟩ := transport_power hρ hρ₁ R hR he p' h₀ h₁
  have hp' : (fun x => m * p' x) = p := by
    funext x
    exact mul_div_cancel₀ _ h.ne'
  refine ⟨fun y => m * q y, fun x y => m * T x y, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun x y => mul_nonneg hm (ht.nonneg x y)
  · intro x
    rw [← mul_sum, ht.row]
    exact congrFun hp' x
  · intro y
    rw [← mul_sum, ht.col]
  · intro x y hxy
    rw [ht.support x y hxy, mul_zero]
  · rw [← mul_sum, hq, mul_one]
  · have ep := ent_scale m p'
    rw [hp', h₁, one_mul] at ep
    rw [ent_scale, hq, one_mul, ep]
    change (1 - ρ) * (m * log (Fintype.card α) + negMulLog m -
      (negMulLog m + m * ent p')) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hg hm]

/-- Conditional entropy gain when the first coordinate moves along R and
the second coordinate is unchanged. -/
theorem transport_joint (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (R : α → α → Prop) (hR : ∀ x, ∃ y, R x y)
    (he : PowerGrowth R ρ) (p : α × β → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    ∃ (q : α × β → ℝ) (T : α × β → α × β → ℝ),
      Transport (fun x y => x.2 = y.2 ∧ R x.1 y.1) p q T ∧
      (∀ y, 0 ≤ q y) ∧ (∑ y, q y = 1) ∧
      (∀ b, ∑ a, q (a, b) = ∑ a, p (a, b)) ∧
      (1 - ρ) * (log (Fintype.card α) + ent (fun b => ∑ a, p (a, b)) - ent p) ≤
        ent q - ent p := by
  classical
  let v := fun b a => p (a, b)
  choose w M ht hsum hg using fun b => transport_mass hρ hρ₁ R hR he (v b)
    (fun a => hp (a, b))
  let q := fun x : α × β => w x.2 x.1
  let T := fun x y : α × β => if x.2 = y.2 then M x.2 x.1 y.1 else 0
  have hj : Transport (fun x y => x.2 = y.2 ∧ R x.1 y.1) p q T := by
    constructor
    · intro x y
      unfold T
      split
      · exact (ht _).nonneg _ _
      · exact le_rfl
    · rintro ⟨a, b⟩
      rw [Fintype.sum_prod_type]
      simpa [T] using (ht b).row a
    · rintro ⟨a, b⟩
      rw [Fintype.sum_prod_type]
      simpa [T, q] using (ht b).col a
    · intro x y hxy
      unfold T
      split
      · rename_i h
        exact (ht _).support _ _ fun h' => hxy ⟨h, h'⟩
      · rfl
  refine ⟨q, T, hj, hj.output_nonneg, hj.output_sum hs, hsum, ?_⟩
  have hv : ∑ b, ∑ a, v b a = 1 := (Fintype.sum_prod_type_right p).symm.trans hs
  have ev : ∑ b, ent (v b) = ent p := by
    unfold ent
    rw [Fintype.sum_prod_type_right (fun x => negMulLog (p x))]
  have ew : ∑ b, ent (w b) = ent q := by
    unfold ent
    rw [Fintype.sum_prod_type_right (fun x => negMulLog (q x))]
  have h := sum_le_sum (s := univ) fun b _ => hg b
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_mul, hv, one_mul,
    sum_sub_distrib, ev, ew] at h
  exact h

end CollatzLocal.Narrow
end
