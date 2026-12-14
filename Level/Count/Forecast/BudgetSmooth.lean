module

public import Level.Count.Forecast.BudgetCapacity
public import Level.Five.SmoothGain
public import Level.Five.IntervalUniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Abel

/-!
# Entropy gained by a translated binary digit

These estimates use natural logarithms. The first has exact moves up to
a common offset. The second has signed carries of magnitude below 2^73.
The end of the sweep needs a noise interval of 256 periods.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset Real FourRoute FourRoute.Smooth

variable {α : Type*} [Fintype α] [AddCommGroup α] {N K L M : ℕ} {ρ : ℝ}

/-- Exact realization up to one common offset, without a carry. -/
theorem exact_gain (hrho : 0 < ρ) (hunit : ρ ≤ 1) (hN : 0 < N)
    {R : Fin N → Fin N → Prop} (hR : ∀ x, ∃ y, R x y) (he : PowerGrowth R ρ)
    {T : Finset α} (hT : T.Nonempty) (a z : α)
    (hm : ∀ i j, R i j → z + j.val • a - i.val • a ∈ T)
    {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    (1 - ρ) * (ent (convolve p (interval a N)) - ent p) ≤ capacity T p := by
  have : NeZero N := ⟨hN.ne'⟩
  let s := fun i : Fin N => i.val • a
  let s' := fun i : Fin N => z + i.val • a
  let J := refinement s p
  have hJ : ∑ x, J x = 1 := sum_refinement hN s hs
  obtain ⟨q, A, ht, hq, hqs, _, hg⟩ :=
    transport_joint hrho hunit R hR he J (refinement_nonneg hp s) hJ
  let w := fun t : (Fin N × α) × (Fin N × α) => A t.1 t.2
  have hw (t) : 0 ≤ w t := ht.nonneg _ _
  obtain ⟨B, hB⟩ := push_transport (R := fun x y => y - x ∈ T) hw
    (fun t => assemble s t.1) (fun t => assemble s' t.2) (by
      rintro ⟨x,y⟩ hxy
      obtain ⟨h₂, h₁⟩ := ht.positive_edge (show 0 < A x y from hxy)
      change (s' y.1 + y.2) - (s x.1 + x.2) ∈ T
      rw [h₂, add_sub_add_right_eq_sub]
      exact hm _ _ h₁)
  unfold w at hB
  rw [push_first ht (assemble s), push_second ht (assemble s'), push_refinement hN] at hB
  have hv := ent_sub_le_capacity hT hB
  have hres : ent (fun b => ∑ i, J (i, b)) = ent (convolve p (interval a N)) :=
    ent_residual a N p
  have hent : ent J = ent p + log N := ent_refinement hN s hs
  rw [Fintype.card_fin, hres, hent] at hg
  linarith only [hg, hv, ent_assemble hN s' hq hqs]

private theorem carry_index {c : ℤ} (hc : |c| < (K : ℤ)) :
    ∃ k : ℕ, k ≤ 2 * K ∧ c + k = (K : ℤ) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hc
  exact ⟨((K : ℤ) - c).toNat, by omega, by omega⟩

omit [Fintype α] in
private theorem align {a B t t₀ b : α} {i j : ℕ} {c : ℤ}
    (he : i • a + t - t₀ = j • a + c • B) (hc : |c| < (K : ℤ)) (hl : 2 * K < L) :
    ∃ k : ℕ, k + (L - 2 * K) ≤ L ∧
      i • a + b + t + k • B = (t₀ + j • a + K • B) + b := by
  obtain ⟨k, hk, hck⟩ := carry_index hc
  have hB : c • B + k • B = K • B := by
    rw [← natCast_zsmul, ← add_zsmul, hck, natCast_zsmul]
  refine ⟨k, by omega, ?_⟩
  calc
    _ = (i • a + t - t₀) + k • B + t₀ + b := by abel
    _ = _ := by rw [he, add_assoc (j • a), hB]; abel

/-- Compare the gain from a digit cell with a move, allowing a second
interval of noise on both endpoints. -/
theorem refined_gain (hrho : 0 < ρ) (hunit : ρ ≤ 1) (hN : 0 < N) {R : Fin N → Fin N → Prop}
    (hR : ∀ x, ∃ y, R x y) (he : PowerGrowth R ρ) {T : Finset α} {a B : α}
    (hr : Realized R T a B K) (hl : 2 * K < L)
    {W : α → ℝ} (hw : ∀ x, 0 ≤ W x) (hs : ∑ x, W x = 1) :
    (1 - ρ) * (ent (convolve W (interval a N)) - ent W) ≤
      capacity T W + (ent (convolve W (interval B L)) - ent W) +
        (2 * (K : ℝ) / L) * log (Fintype.card α) := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨t₀, ht₀, hrow⟩ := hr
  let s := fun i : Fin N => i.val • a
  let s' := fun i : Fin N => t₀ + i.val • a + K • B
  let J := refinement s W
  have hJ : ∑ z, J z = 1 := sum_refinement hN s hs
  obtain ⟨q, A, ht, hq, hqs, _, hg⟩ :=
    transport_joint hrho hunit R hR he J (refinement_nonneg hw s) hJ
  have hmove (x y : Fin N × α) (hxy : x.2 = y.2 ∧ R x.1 y.1) :
      ∃ t ∈ T, ∃ k : ℕ, k + (L - 2 * K) ≤ L ∧
        assemble s x + t + k • B = assemble s' y := by
    obtain ⟨t, hmem, c, hc, hsmall⟩ := hrow x.1 y.1 hxy.2
    refine ⟨t, hmem, ?_⟩
    unfold assemble
    rw [hxy.1]
    exact align hc hsmall hl
  have hu := transport_bound ht hJ ⟨t₀, ht₀⟩ (assemble s) (assemble s') B
    (Nat.sub_pos_of_lt hl) (Nat.sub_le L (2 * K)) hmove
  have hpush : push J (assemble s) = W := push_refinement hN s W
  have hres : ent (fun b => ∑ i, J (i, b)) = ent (convolve W (interval a N)) :=
    ent_residual a N W
  have hent : ent J = ent W + log N := ent_refinement hN s hs
  have hl' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hfrac : 1 - ((L - 2 * K : ℕ) : ℝ) / L = (2 * (K : ℝ) / L) := by
    rw [Nat.cast_sub hl.le, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  rw [hpush, hfrac] at hu
  rw [Fintype.card_fin, hres, hent] at hg
  linarith only [hg, hu, ent_assemble hN s' hq hqs]

/-- The auxiliary noise costs at most L/M. The capacity used here is
that of the original input before either convolution. -/
theorem cyclic_gain (hrho : 0 < ρ) (hunit : ρ ≤ 1) (hN : 0 < N) {R : Fin N → Fin N → Prop}
    (hR : ∀ x, ∃ y, R x y) (he : PowerGrowth R ρ) {T : Finset α} {a B : α}
    (hr : Realized R T a B K) (hl : 2 * K < L) (hM : 0 < M)
    {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    (1 - ρ) * (ent (convolve (convolve p (interval B M)) (interval a N)) -
      ent (convolve p (interval B M))) ≤
      capacity T p + (L : ℝ) / M + (2 * (K : ℝ) / L) * log (Fintype.card α) := by
  have hw := interval_nonneg B M
  have hsw := sum_interval B hM
  have hT : T.Nonempty := by obtain ⟨t, ht, _⟩ := hr; exact ⟨t, ht⟩
  have h₁ := refined_gain hrho hunit hN hR he hr hl (convolve_nonneg hp hw)
    (by rw [sum_convolve, hsw, hs, one_mul])
  have h₂ := capacity_convolve_le hT hp hw hsw
  have h₃ := ent_convolve_interval_add_le_ratio hp hs B hM (show 0 < L by omega)
  linarith only [h₁, h₂, h₃]

/-- At most 100 blocks are used. This error costs less than 1/16000 bit per block. -/
theorem active_gain (hrho : 0 < ρ) (hunit : ρ ≤ 1) (hN : 0 < N)
    {R : Fin N → Fin N → Prop} (hR : ∀ x, ∃ y, R x y) (he : PowerGrowth R ρ)
    {T : Finset α} {a B : α} (hr : Realized R T a B (2 ^ 73)) (hM : 2 ^ 134 ≤ M)
    (hsize : log (Fintype.card α) ≤ 19020)
    {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    (1 - ρ) * (ent (convolve (convolve p (interval B M)) (interval a N)) -
      ent (convolve p (interval B M))) ≤ capacity T p + log 2 / 16000 := by
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hsize' : ((2 ^ 103 : ℕ) : ℝ) / M ≤ 1 / 2 ^ 31 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (show 2 ^ 103 * 2 ^ 31 ≤ M by rw [← pow_add]; exact hM)
  have h := cyclic_gain hrho hunit hN hR he hr
    (show 2 * 2 ^ 73 < (2 : ℕ) ^ 103 by decide +kernel) hm hp hs
  push_cast at h hsize'
  linarith only [h, hsize', hsize, log_two_gt_d9]

/-- Enough complete periods recover the full deficit to within .01 bit. -/
theorem terminal_gain {D : ℕ} {B : α} {p : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hB : Set.InjOn (fun i : ℕ => i • B) ↑(range D)) (hD : 0 < D) (hM : 256 * D ≤ M) :
    log D - ent (convolve p (interval B M)) ≤ log 2 / 100 := by
  have hm : 0 < M := lt_of_lt_of_le (by positivity) hM
  have ht : (D : ℝ) / M ≤ 1 / 256 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast hM
  linarith only [ent_convolve_interval_deficit_le hp hs hB hD hm, ht, log_two_gt_d9]

end CollatzLocal.Narrow
end
