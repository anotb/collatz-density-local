module
public import D37NoiseJoin
public import D37NoisePack

/-! A pair of nonnegative prices per count suffices. For a height bound c,
the formula for the squared Fourier weight is the extremal tangent of
x(c−x) under a linear budget h+zx. The resulting payment is affine in the
unrestricted head mass, hence it can be computed by a single product. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 7500

def slope (c h z : ℝ) : ℝ := (√h + √(h+z*c))^2 / c^2

theorem envelope (c h z x : ℝ) (hc : 0 ≤ c) (hh : 0 ≤ h) (hz : 0 ≤ z)
    (hx : 0 ≤ x) :
    slope c h z * charge c x ≤ h + z*x := by
  let u := min x (c/2)
  have hu : 0 ≤ u := le_min hx (by positivity)
  have ht : h+z*u ≤ h+z*x := add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hz) _
  refine le_trans ?_ ht
  rcases eq_or_lt_of_le hc with h0|h0
  · rw [slope,← h0]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,div_zero,zero_mul]
    positivity
  have hw : (√h + √(h+z*c))^2 * (u*(c-u)) +
      ((c-u)*√h-u*√(h+z*c))^2 = (h+z*u)*c^2 := by
    have h1 := Real.sq_sqrt hh
    have h2 := Real.sq_sqrt (show 0 ≤ h+z*c by positivity)
    linear_combination ((c-u)*c)*h1 + (u*c)*h2
  rw [slope,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < c^2)]
  rw [← hw]
  exact le_add_of_nonneg_right (sq_nonneg _)

structure Line where
  offsets : ℕ
  slopes : ℕ
  cap : ℕ

def heightAt (r : ℕ) := rate (mesh r) (616+stop r) * bound r

def diagonal (r : ℕ) (l : Line) (i : ℕ) :=
  slope (heightAt r) (field 160 l.offsets i) (weight l.slopes i) / 2^80

def bank (r : ℕ) (l : Line) : Columns where
  counts := range 1392
  groups := {0}
  c := fun _ => diagonal r l
  pos := by
    intros
    unfold diagonal slope
    positivity

theorem payment (r : ℕ) (l : Line) (E : ℕ → ℝ) (he : ∀ i, 0 ≤ E i) :
    (bank r l).toll E = ∑ i ∈ range 1392, diagonal r l i * E i := by
  rw [Columns.toll,bank]
  dsimp only
  rw [sum_singleton]
  exact Real.sq_sqrt (sum_nonneg fun i _ =>
    mul_nonneg (by unfold diagonal slope; positivity) (he i))

theorem charge_nonneg {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) : 0 ≤ charge c x :=
  mul_nonneg (le_min hx (by positivity))
    (sub_nonneg.mpr ((min_le_right _ _).trans (by linarith only [hc])))

theorem affine (d : Datum) (r : ℕ) (l : Line) :
    (bank r l).toll (slicePrice d r) ≤
      (∑ i ∈ range 1392, ((field 160 l.offsets i:ℝ) + (weight l.slopes i:ℝ) *
        (751*(deposited d (stop r) i:ℝ)/(10^9*2^(stop r)))))/2^80 := by
  have hc : 0 ≤ heightAt r := by unfold heightAt rate; positivity
  have he (i : ℕ) : 0 ≤ slicePrice d r i := by
    unfold slicePrice
    exact charge_nonneg hc (by positivity)
  rw [payment r l (slicePrice d r) he,sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [diagonal,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (envelope _ _ _ _ hc (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)) (by positivity)

def ClockTest (r : ℕ) (l : Line) : Prop :=
  ∀ a, mesh r < a → a ≤ mesh (r+1) → ∀ ξ : CollatzPosDens.ResidueGroup a, IsUnit ξ →
    ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) →
    (∑ i ∈ range 1392, ‖wave (616+stop (r+1)) ξ i‖ * x i)^2 ≤
      ∑ i ∈ range 1392, diagonal (r+1) l i * x i^2

theorem controls {r : ℕ} {l : Line} (h : ClockTest r l) : Controls (bank (r+1) l) r := by
  intro a h1 h2 ξ hξ x hx
  have ht := h a h1 h2 ξ hξ x hx
  rw [Columns.relay,bank]
  dsimp only
  rw [sum_singleton]
  exact (Real.le_sqrt_of_sq_le ht)

#print axioms envelope
#print axioms payment
#print axioms affine
#print axioms controls
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
