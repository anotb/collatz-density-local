module

public import Level.Five.TelescopeStep
public import Level.Five.SmoothPush
public import Level.Five.IntervalCyclic
public import Level.Five.IntervalAdd
public import Level.Count.Forecast.BudgetState
public import Level.Count.Forecast.BudgetSmooth
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Restoring a uniform low digit and coupling the two outputs

The auxiliary index type may be arbitrarily large. All sums and changes
of variables here are identities for general finite types.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset Real FourRoute FourRoute.Smooth

section

variable {α β : Type*} [Fintype α] [Fintype β] {Q : ℕ}

/-- An injective packing with a uniform low digit gives a product law. -/
theorem restore_at [AddCommGroup β] (p : α → ℝ) (B : β) (hi : α → β)
    (f : Fin Q → α → β) (h : Function.Injective (fun a : Fin Q × α => f a.1 a.2))
    (he : ∀ v x, f v x = v.val • B + hi x) (v : Fin Q) (x : α) :
    convolve (push p hi) (interval B Q) (f v x) = (Q : ℝ)⁻¹ * p x := by
  classical
  have hrow (y : α) :
      interval B Q (f v x - hi y) = if y = x then (Q : ℝ)⁻¹ else 0 := by
    have hyd (a : ℕ) (ha : a ∈ range Q) :
        (a • B = f v x - hi y) ↔ a = v.val ∧ y = x := by
      rw [eq_sub_iff_add_eq]
      constructor
      · intro hb
        have hh : f (⟨a, mem_range.mp ha⟩ : Fin Q) y = f v x := (he _ _).trans hb
        have hp : ((⟨a, mem_range.mp ha⟩ : Fin Q), y) = (v, x) := h hh
        exact ⟨congrArg (fun z : Fin Q × α => z.1.val) hp, congrArg Prod.snd hp⟩
      · rintro ⟨rfl, rfl⟩
        exact (he v _).symm
    have ht : (∑ i ∈ range Q, if i • B = f v x - hi y then (1 : ℝ) else 0) =
        ∑ i ∈ range Q, if i = v.val ∧ y = x then (1 : ℝ) else 0 :=
      sum_congr rfl fun i hmem => if_congr (hyd i hmem) rfl rfl
    rw [interval, ht]
    by_cases hy : y = x
    · simp [hy, v.isLt]
    · simp [hy]
  rw [convolve_push]
  simp only [hrow, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  exact mul_comm _ _

theorem uniform_low (f : Fin Q → α → β) (splitSum : ∀ g : β → ℝ,
    (∑ z, g z) = ∑ v, ∑ x, g (f v x)) (hQ : 0 < Q)
    {p : α → ℝ} {q : β → ℝ} (hs : ∑ x, p x = 1)
    (he : ∀ v x, q (f v x) = (Q : ℝ)⁻¹ * p x) :
    ent q = ent p + log Q := by
  rw [ent, splitSum]
  simp_rw [he]
  have hu := ent_scale (Q : ℝ)⁻¹ p
  simp only [hs, one_mul, negMulLog_def, log_inv] at hu
  change (∑ _ : Fin Q, ent (fun x => (Q : ℝ)⁻¹ * p x)) = ent p + _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hu]
  have hq : (Q : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end

private theorem by_test {α : Type*} [Fintype α] {p q : α → ℝ}
    (he : ∀ f : α → ℝ, (∑ i, p i * f i) = ∑ i, q i * f i) : p = q := by
  classical
  funext i
  simpa [mul_ite] using he (fun z => if z = i then 1 else 0)

theorem split_transport {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (pack : ι → α → β) (e : α ≃ α) (splitSum : ∀ g : β → ℝ,
      (∑ z, g z) = ∑ v, ∑ x, g (pack v x))
    {p : β → ℝ} {w : ι → ℝ}
    {A V : ι → α → ℝ}
    {R : ι → α → α → Prop}
    {M : ι → α → α → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hs : ∑ x, p x = 1)
    (hA : ∀ v x, p (pack v x) = w v * A v x)
    (ht : ∀ v, Transport (R v) ((A v) ∘ e.symm) (V v) (M v)) :
    ∃ f : ι × α × α → ℝ,
      (∀ z, 0 ≤ f z) ∧ (∑ z, f z = 1) ∧
      push f (fun z => pack z.1 z.2.1) = p ∧
      push f (fun z => z.2.1) = mix w A ∧
      push f (fun z => z.2.2) = mix w V ∧
      ∀ z, 0 < f z → R z.1 (e z.2.1) z.2.2 := by
  let f := fun z : ι × α × α =>
    w z.1 * M z.1 (e z.2.1) z.2.2
  have hf (z) : 0 ≤ f z := mul_nonneg (hw _) ((ht _).nonneg _ _)
  have hrow (g : ι → α → ℝ) :
      (∑ z, f z * g z.1 z.2.1) = ∑ v, ∑ x, w v * A v x * g v x := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    change (∑ y, w v * M v (e x) y * g v x) = _
    rw [← sum_mul, ← mul_sum, (ht v).row, Function.comp_apply, e.symm_apply_apply]
  have hsrc : push f (fun z => pack z.1 z.2.1) = p := by
    apply by_test
    intro g
    rw [push_test, hrow (fun v x => g (pack v x)), splitSum (fun x => p x * g x)]
    simp_rw [hA]
  have hmass : ∑ z, f z = 1 := by rw [← sum_push f (fun z => pack z.1 z.2.1), hsrc, hs]
  refine ⟨f, hf, hmass, hsrc, ?_, ?_, ?_⟩
  · apply by_test
    intro g
    rw [push_test, hrow (fun _ x => g x)]
    simp only [mix, sum_mul]
    rw [sum_comm]
  · apply by_test
    intro g
    rw [push_test]
    have hcol (y : α) : (∑ v, ∑ x : α, f (v,x,y)) = mix w V y := by
      unfold mix
      refine sum_congr rfl fun v _ => ?_
      change (∑ x, w v * M v (e x) y) = _
      rw [← mul_sum, ← (ht v).col y]
      exact congrArg (fun a => w v * a) (Equiv.sum_comp e (fun x => M v x y))
    rw [Fintype.sum_prod_type]
    have hterm (v : ι) :
        (∑ z : α × α, f (v,z) * g z.2) =
        ∑ y, ∑ x, f (v,x,y) * g y := Fintype.sum_prod_type_right _
    simp_rw [hterm]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← hcol y]
    simp only [sum_mul]
  · intro z hz
    exact (ht z.1).positive_edge (pos_of_mul_pos_right hz (hw _))

end CollatzLocal.Narrow.Sweep
end

/-!
# Reinstating thirteen ternary digits under interval noise

A multiple of the radix together with a fresh uniform remainder
recovers exactly log(radix) additional entropy.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset Real FourRoute FourRoute.Smooth
open Block (Coord)

variable {n : ℕ}

/-- Include the smaller cyclic group as the subgroup of multiples of 3¹³. -/
noncomputable def high (x : Coord n) : Coord (n + 13) :=
  1594323 * x.val

theorem pack_eq (v : Fin 1594323) (x : Coord n) :
    pack v x = (v.val : Coord (n + 13)) + high x := by
  simp [pack, high]

theorem high_int (hn : 1 ≤ n) {x : Coord n} {a : ℤ} (h : (a : Coord n) = x) :
    high x = 1594323 * (a : Coord (n + 13)) := by
  have hr : ((x.val : ℤ) : Coord n) = (a : Coord n) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, h]
  have hv := ((ZMod.intCast_eq_intCast_iff _ _ _).mp hr).mul_left' (c := 1594323)
  have hm : (1594323 : ℤ) * x.val ≡ 1594323 * a [ZMOD ((3 ^ (n + 13 - 1) : ℕ) : ℤ)] := by
    rw [size_next hn, Nat.cast_mul, Nat.cast_ofNat]
    exact hv
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm
  simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, high] using he

private theorem pack_sub (hn : 1 ≤ n) (v : Fin 1594323) (x : Coord n) (i : ℕ) :
    pack v x - i • ((1594323 : ℕ) • (1 : Coord (n + 13))) = pack v (x - i • 1) := by
  have h : (((x.val : ℤ) - i : ℤ) : Coord n) = x - i • 1 := by
    simp [nsmul_eq_mul]
  rw [pack_eq, pack_eq, high_int hn h]
  simp only [high, nsmul_eq_mul, mul_one, Int.cast_sub, Int.cast_natCast, Nat.cast_ofNat]
  ring

theorem restored (hn : 1 ≤ n) {p : Coord n → ℝ} (hs : ∑ x, p x = 1)
    {M : ℕ} (hm : 0 < M) :
    ent (convolve (push p high) (interval 1 (1594323 * M))) =
      ent (convolve p (interval 1 M)) + log 1594323 := by
  let q := convolve p (interval 1 M)
  have hq : ∑ x, q x = 1 := by
    unfold q
    rw [sum_convolve, hs, sum_interval 1 hm, one_mul]
  have he (v : Fin 1594323) (x : Coord n) :
      convolve (push p high) (interval 1 (1594323 * M)) (pack v x) =
        (1594323 : ℝ)⁻¹ * q x := by
    unfold q
    rw [convolve_interval_mul, convolve_interval, convolve_interval p 1 M x,
      mul_left_comm (1594323 : ℝ)⁻¹]
    apply congrArg ((M : ℝ)⁻¹ * ·)
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pack_sub hn]
    apply restore_at p 1 high pack (pack_bijective hn).1
    intro a b
    rw [pack_eq, nsmul_eq_mul, mul_one]
  have hr := uniform_low pack (sum_pack hn) (by decide) hq he
  rw [Nat.cast_ofNat] at hr
  exact hr

end CollatzLocal.Narrow.Sweep
end

/-!
# Two observable outputs of a conditional transport

Record the low residue, the original high coordinate and the output.
Forgetting the low residue gives the same coupling for the unperturbed
and physical probes of any active block.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset Real FourRoute FourRoute.Smooth
open FourRoute.Sweep (scaleEquiv)
open Block (Coord)

variable {n d : ℕ}

/-- Write the coordinates with explicit cardinality on both sides of
the scaling equivalence. -/
noncomputable def dilation (n d : ℕ) : Coord n ≃ Coord n := scaleEquiv n d

noncomputable def rescale (n d : ℕ) (p : Coord n → ℝ) : Coord n → ℝ :=
  FourRoute.Sweep.scaled n d p

theorem dilation_apply (n d : ℕ) (x : Coord n) : dilation n d x = 2 ^ d * x := rfl

theorem rescale_mul (n d : ℕ) (p : Coord n → ℝ) (x : Coord n) :
    rescale n d p (2 ^ d * x) = p x := FourRoute.Sweep.scaled_mul n d p x

theorem ent_rescale (n d : ℕ) (p : Coord n → ℝ) :
    ent (rescale n d p) = ent p := FourRoute.Sweep.ent_scaled n d p

theorem sum_rescale (n d : ℕ) (p : Coord n → ℝ) :
    ∑ x, rescale n d p x = ∑ x, p x := FourRoute.Sweep.sum_scaled n d p

theorem rescale_nonneg (d : ℕ) {p : Coord n → ℝ} (hp : ∀ x, 0 ≤ p x) (y : Coord n) :
    0 ≤ rescale n d p y := FourRoute.Sweep.scaled_nonneg (n := n) d hp y

theorem rescale_rescale (n d h : ℕ) (p : Coord n → ℝ) :
    rescale n h (rescale n d p) = rescale n (d + h) p :=
  FourRoute.Sweep.scaled_scaled n d h p

theorem ent_rescale_interval (p : Coord n → ℝ) (d : ℕ) (b : Coord n) (M : ℕ) :
    ent (convolve (rescale n d p) (interval (2 ^ d * b) M)) = ent (convolve p (interval b M)) :=
  FourRoute.Sweep.ent_scaled_interval (n := n) p d b M

theorem noise_eq (p : Coord n → ℝ) (d : ℕ) :
    noise p d = 65536 * (ent (convolve (rescale n d p) (interval 1 (2 ^ d))) - ent p) / log 2 :=
  rfl

theorem mix_scaled {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → Coord n → ℝ) (d : ℕ) :
    mix w (fun v => rescale n d (A v)) = rescale n d (mix w A) := rfl

theorem sample_law {p : Coord (n + 13) → ℝ} {w : Fin 1594323 → ℝ}
    {A V : Fin 1594323 → Coord n → ℝ}
    {R : Fin 1594323 → Coord n → Coord n → Prop}
    {M : Fin 1594323 → Coord n → Coord n → ℝ}
    (hn : 1 ≤ n) (hw : ∀ v, 0 ≤ w v) (hs : ∑ x, p x = 1)
    (hA : ∀ v x, p (pack v x) = w v * A v x)
    (ht : ∀ v, Transport (R v) (rescale n d (A v)) (V v) (M v)) :
    ∃ f : Fin 1594323 × Coord n × Coord n → ℝ,
      (∀ z, 0 ≤ f z) ∧ (∑ z, f z = 1) ∧
      push f (fun z => pack z.1 z.2.1) = p ∧
      push f (fun z => z.2.1) = mix w A ∧
      push f (fun z => z.2.2) = mix w V ∧
      ∀ z, 0 < f z → R z.1 (2 ^ d * z.2.1) z.2.2 :=
  split_transport pack (dilation n d) (sum_pack hn) hw hs hA ht

end CollatzLocal.Narrow.Sweep
end

/-!
# The initial entropy curve and its probes

Each probe uses the same binary dilation on the current law and on
the length of the noise interval. Its value is minus the deficit of
the blurred law, in units of 1/65536 bit.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset Real FourRoute
open Block (Coord)

variable {n M : ℕ} {p : Coord n → ℝ}

noncomputable def probe (p : Coord n → ℝ) (M d : ℕ) : ℝ :=
  -loss (n := n) (convolve (rescale n d p) (interval 1 (2 ^ d * M)))

noncomputable def base (p : Coord n → ℝ) (k : ℕ) : ℝ :=
  noise p (64 + k) - loss p

/-- For every later position, a single scalar bound on the accumulated error. -/
def Aligned (F : ℕ → ℝ) (p : Coord n → ℝ) (M i k : ℕ) : Prop :=
  ∀ u : ℕ, |probe p M u - F (k + u)| ≤ (i : ℝ) * (65536 / 10000000)

def checkpoint (G : Finset ℕ) (F : ℕ → ℝ) (n e i k : ℕ) (v : ℝ) : Prop :=
  ∃ (p : Coord n → ℝ) (M : ℕ),
    State G n e p ∧ 2 ^ 64 ≤ M ∧ loss p = v ∧ Aligned F p M i k

theorem scaled_shift (p : Coord n → ℝ) (d : ℕ) (u : Coord n) :
    rescale n d (fun x => p (x - u)) = fun x => rescale n d p (x - 2 ^ d * u) := by
  funext x
  obtain ⟨y, rfl⟩ := (dilation n d).surjective x
  rw [dilation_apply, ← mul_sub, rescale_mul, rescale_mul]

theorem shifted_loss (p : Coord n → ℝ) (d : ℕ) (u : Coord n) :
    loss (n := n) (fun x => rescale n d p (x - u)) = loss p := by
  rw [loss, loss, ent_shift, ent_rescale]

theorem padded (p : Coord n → ℝ) (l : ℕ) (z : Coord n) :
    Aligned (base p) (fun x => rescale n (64 + l) p (x - z)) (2 ^ (64 + l)) 0 l := by
  intro u
  rw [probe, loss, scaled_shift, rescale_rescale, convolve_shift, ent_shift, base, noise_eq, loss,
    ← pow_add, Nat.add_comm u, Nat.add_assoc 64]
  rw [Nat.cast_zero, zero_mul, abs_nonpos_iff]
  ring

theorem interval_step (p : Coord n → ℝ) (k d L : ℕ) :
    ent (convolve (rescale n (k + d) p) (interval 1 (2 ^ d * L))) -
      ent (convolve (rescale n k p) (interval 1 L)) =
    ent (convolve (convolve (rescale n (k + d) p) (interval (2 ^ d) L))
      (interval 1 (2 ^ d))) -
      ent (convolve (rescale n (k + d) p) (interval (2 ^ d) L)) := by
  have h := ent_rescale_interval (rescale n k p) d 1 L
  rw [mul_one, rescale_rescale] at h
  rw [convolve_interval_mul_swap, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one, h]

theorem noise_mono (hp : ∀ x, 0 ≤ p x) (k : ℕ) : noise p k ≤ noise p (k + 1) := by
  have hv := interval_step p k 1 (2 ^ k)
  rw [← pow_add, Nat.add_comm 1] at hv
  have h := ent_convolve_interval_ge
    (convolve_nonneg (rescale_nonneg (n := n) (k + 1) hp) (interval_nonneg (2 ^ 1) (2 ^ k)))
    1 (by positivity : 0 < (2 : ℕ) ^ 1)
  rw [noise_eq, noise_eq]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  linarith only [hv, h]

theorem first_bill (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    noise p 155 ≤ 155 * 65536 := by
  have h := ent_convolve_interval_le (rescale_nonneg (n := n) 155 hp)
    ((sum_rescale n 155 p).trans hs) 1 (by positivity : 0 < (2 : ℕ) ^ 155)
  rw [ent_rescale, Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_ofNat] at h
  rw [noise_eq, div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))]
  linarith only [h]

private theorem entire {L : ℕ} (h : 317 * (n - 1) ≤ 200 * L) :
    3 ^ (n - 1) ≤ 2 ^ L := by
  apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
  calc
    (3 ^ (n - 1)) ^ 200 = (3 ^ 200) ^ (n - 1) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2 ^ 317) ^ (n - 1) := Nat.pow_le_pow_left (by decide +kernel) _
    _ ≤ (2 ^ L) ^ 200 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm L]
      exact Nat.pow_le_pow_right (by decide) h

theorem covered {m D : ℕ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (h : 317 * (n - 1) ≤ 200 * (m * D + 238)) :
    loss p - noise p 155 - 65536 / 100 ≤ base p (m * D + 182) - base p 91 := by
  let d := 64 + (m * D + 182)
  have hl : 256 * 3 ^ (n - 1) ≤ 2 ^ d := by
    rw [show d = 8 + (m * D + 238) by unfold d; omega, pow_add]
    exact Nat.mul_le_mul_left _ (entire h)
  have hb := terminal_gain (D := 3 ^ (n - 1)) (rescale_nonneg (n := n) d hp) ((sum_rescale n d p).trans hs)
    (interval_unit_inj (show IsUnit (1 : Coord n) from isUnit_one))
    (show 0 < 3 ^ (n - 1) by positivity) hl
  rw [Nat.cast_pow, Nat.cast_ofNat] at hb
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  rw [base, base, show 64 + 91 = 155 by decide]
  change loss p - noise p 155 - 65536 / 100 ≤ noise p d - loss p - (noise p 155 - loss p)
  rw [noise_eq, noise_eq]
  unfold loss
  field_simp
  linarith only [hb]

theorem coord_size (hn : n ≤ 12000) : log (Fintype.card (Coord n)) ≤ 19020 := by
  rw [ZMod.card, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have hn' : ((n - 1 : ℕ) : ℝ) ≤ 12000 := by exact_mod_cast ((Nat.sub_le n 1).trans hn)
  have h3 : log 3 ≤ (3 : ℝ) / 2 := by linarith only [log_three_lt_d9]
  have h := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (n - 1))
  linarith only [h, hn']

end CollatzLocal.Narrow.Sweep
end
