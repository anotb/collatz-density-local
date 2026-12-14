module

public import Level.Route.Defs
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.NormNum
public import Level.Count.Selection.ProfileInterval

/-!
# From a normal shift on binary addresses to a cyclic sumset

A fixed unit and an offset convert a binary displacement to a member of
the sumset of allowed translations. Changing the sign of the unit and
the offset covers the reflected version.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

open Finset
open Route (P)
open scoped Pointwise

/-! ## Mesh comparison on the two sides of the input probability -/

section

variable {F : ℝ → ℝ} {w lo hi x y N : ℕ} {a b p q : ℝ}

private theorem gain_at (h : Shape F) (ha : 0 ≤ a) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hb : F a ≤ b) (hq : q ≤ F p) (hap : a ≤ p) : a * q ≤ b * p := by
  have hp' := hp.1
  have hba : 0 ≤ b := by
    have h' := h.mono (show 0 ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
      ⟨ha, hap.trans hp.2⟩ ha
    exact h.zero.ge.trans (h'.trans hb)
  rcases ha.eq_or_lt with he | hpa
  · rw [← he, zero_mul]
    exact mul_nonneg hba hp'.le
  have hh := (div_le_div_iff₀ hp' hpa).mp (h.gain hpa hap hp.2)
  calc
    _ ≤ a * F p := mul_le_mul_of_nonneg_left hq ha
    _ = F p * a := mul_comm _ _
    _ ≤ F a * p := hh
    _ ≤ _ := mul_le_mul_of_nonneg_right hb hp'.le

private theorem gain_power (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (h : a * q ≤ b * p) (hl : p ^ w * 2 ^ lo ≤ 1) (hu : 1 ≤ q ^ w * 2 ^ hi) :
    a ^ w * 2 ^ lo ≤ b ^ w * 2 ^ hi := by
  calc
    _ ≤ a ^ w * 2 ^ lo * (q ^ w * 2 ^ hi) := le_mul_of_one_le_right (by positivity) hu
    _ = (a * q) ^ w * (2 ^ lo * 2 ^ hi) := by rw [mul_pow]; ring
    _ ≤ (b * p) ^ w * (2 ^ lo * 2 ^ hi) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ha hq) h _) (by positivity)
    _ = b ^ w * 2 ^ hi * (p ^ w * 2 ^ lo) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hl

private theorem pay_two {A B X Y : ℝ}
    (hl : hi + 2 ≤ lo) (hx : X ≤ A * 2) (hy : B ≤ Y * 2)
    (h : A * 2 ^ lo ≤ B * 2 ^ hi) : X * 2 ^ (lo - hi - 2) ≤ Y := by
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ (hi + 2))
  calc
    _ = X * 2 ^ lo := by
      rw [mul_assoc, ← pow_add, show lo - hi - 2 + (hi + 2) = lo by omega]
    _ ≤ A * 2 * 2 ^ lo := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = A * 2 ^ lo * 2 := by ac_rfl
    _ ≤ B * 2 ^ hi * 2 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ Y * 2 * 2 ^ hi * 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy (by positivity)) (by positivity)
    _ = _ := by rw [pow_add, pow_two]; ac_rfl

private theorem counts {i j : ℕ} (hn : 0 < N)
    (h : (x / (N : ℝ)) ^ w * 2 ^ i ≤ (y / (N : ℝ)) ^ w * 2 ^ j) :
    x ^ w * 2 ^ i ≤ y ^ w * 2 ^ j := by
  rw [div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (by positivity)] at h
  exact_mod_cast h

/-- The two alternatives in the cyclic growth bound, using one input
mesh upper bound and one output mesh lower bound. -/
theorem mesh_growth (h : Shape F) (hn : 0 < N) (hxy : x ≤ y)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hq : 0 ≤ q)
    (hab : F a ≤ b) (hpq : q ≤ F p)
    (hl : p ^ w * 2 ^ lo ≤ 1) (hu : 1 ≤ q ^ w * 2 ^ hi)
    (hx : (x / (N : ℝ)) ^ w ≤ a ^ w * 2)
    (hy : b ^ w ≤ (y / (N : ℝ)) ^ w * 2) :
    x ^ w * 2 ^ (lo - hi - 2) ≤ y ^ w ∨
      N ^ w * 2 ^ (lo - hi - 2) ≤ y ^ w * 2 ^ lo := by
  by_cases hc : hi + 2 ≤ lo
  · rcases le_total a p with hap|hpa
    · left
      have eg := gain_power ha.1 hb hq (gain_at h ha.1 hp hab hpq hap) hl hu
      have eb := pay_two hc hx hy eg
      simpa only [pow_zero, mul_one] using counts (x := x) (y := y) (w := w)
        (i := lo - hi - 2) (j := 0) hn (by simpa only [pow_zero, mul_one] using eb)
    right
    have eq : q ≤ b := hpq.trans ((h.mono ⟨hp.1.le, hp.2⟩ ha hpa).trans hab)
    have he : 1 ≤ b ^ w * 2 ^ hi :=
      hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq eq _) (by positivity))
    apply counts hn
    rw [div_self (by positivity : (N : ℝ) ≠ 0), one_pow]
    refine pay_two (A := 1) (B := b ^ w * 2 ^ lo) hc (by norm_num) ?_ ?_
    · rw [mul_right_comm _ (2 ^ lo)]
      exact mul_le_mul_of_nonneg_right hy (by positivity)
    rw [mul_right_comm _ (2 ^ lo)]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  left
  rw [show lo - hi - 2 = 0 by omega, pow_zero, mul_one]
  exact Nat.pow_le_pow_left hxy _

end

/-! ## Complete periods and the two one-unit allowances -/

section
variable {m n : ℕ}

/-- At this precision there are enough whole periods for the two
one-unit allowances. -/
theorem periods (hm : 317 * n + 6000 ≤ 200 * m) : 131072 * P n ≤ 2 ^ m := by
  have h : P n ≤ 2 ^ (m - 17) := by
    unfold P
    apply le_of_pow_le_pow_left₀ (n := 200) (by decide) (by positivity)
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (n - 1), pow_mul]
    calc
      _ ≤ (2 ^ 317) ^ (n - 1) := Nat.pow_le_pow_left (by decide +kernel) _
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2 ^ 17 * 2 ^ (m - 17) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [← pow_add, show 17 + (m - 17) = m by omega]

def lifted (m : ℕ) (e : ZMod (P n) → ZMod (P n)) (X : Finset (ZMod (P n))) : Finset ℕ :=
  (range (2 ^ m)).filter fun x : ℕ => e x ∈ X

private theorem whole {e : ZMod (P n) → ZMod (P n)} (he : Function.Bijective e)
    (X : Finset (ZMod (P n))) (k : ℕ) :
    ((range (k * P n)).filter fun x : ℕ => e x ∈ X).card = k * X.card := by
  have h : ((range (P n)).filter fun x : ℕ => e x ∈ X).card = X.card := by
    refine card_bij (fun x _ => e x) (fun x hx => (mem_filter.mp hx).2) ?_ ?_
    · intro x hx y hy hxy
      have hv := congrArg ZMod.val (he.injective hxy)
      rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hy).1)] at hv
    · intro y hy
      obtain ⟨x, rfl⟩ := he.surjective y
      exact ⟨x.val, mem_filter.mpr ⟨mem_range.mpr x.val_lt, by simpa using hy⟩, by simp⟩
  rw [card_filter] at h ⊢
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    rw [h]

private theorem bracket (hm : 317 * n + 6000 ≤ 200 * m)
    {e : ZMod (P n) → ZMod (P n)} (he : Function.Bijective e)
    (X : Finset (ZMod (P n))) :
    131071 * X.card * 2 ^ m ≤ (lifted m e X).card * (131072 * P n) ∧
    131071 * (lifted m e X).card * P n ≤ X.card * (131072 * 2 ^ m) := by
  let k := 2 ^ m / P n
  have hk : k * P n ≤ 2 ^ m := Nat.div_mul_le_self _ _
  have hs : 2 ^ m ≤ (k + 1) * P n := by
    have hr := Nat.mod_lt (2 ^ m) (NeZero.pos (P n))
    have hd : k * P n + 2 ^ m % P n = 2 ^ m := Nat.div_add_mod' _ _
    rw [Nat.add_mul, one_mul]
    omega
  have h₁ : k * X.card ≤ (lifted m e X).card := by
    rw [← whole he X k]
    exact card_le_card (filter_subset_filter (fun x : ℕ => e x ∈ X) (range_mono hk))
  have h₂ : (lifted m e X).card ≤ (k + 1) * X.card := by
    rw [← whole he X (k + 1)]
    exact card_le_card (filter_subset_filter (fun x : ℕ => e x ∈ X) (range_mono hs))
  have hsize := periods hm
  have h₃ : 131071 * 2 ^ m ≤ 131072 * (k * P n) := by
    rw [Nat.add_mul, one_mul] at hs
    omega
  have h₄ : 131071 * ((k + 1) * P n) ≤ 131072 * 2 ^ m := by
    rw [Nat.add_mul, one_mul]
    omega
  constructor
  · calc
      _ = 131071 * 2 ^ m * X.card := by ac_rfl
      _ ≤ 131072 * (k * P n) * X.card := Nat.mul_le_mul_right _ h₃
      _ = k * X.card * (131072 * P n) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ h₁
  · calc
      _ = (lifted m e X).card * (131071 * P n) := by ac_rfl
      _ ≤ (k + 1) * X.card * (131071 * P n) := Nat.mul_le_mul_right _ h₂
      _ = X.card * (131071 * ((k + 1) * P n)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ h₄

/-- Bernoulli's inequality avoids expanding the large integer powers. -/
private theorem absorb {x y : ℝ} (hx : 0 ≤ x)
    (h : 131071 / 131072 * x ≤ y) : x ^ 65536 ≤ y ^ 65536 * 2 := by
  have h₁ : (1 / 2 : ℝ) ≤ (131071 / 131072 : ℝ) ^ 65536 := by
    rw [show (131071 / 131072 : ℝ) = 1 + -(1 / 131072 : ℝ) by norm_num]
    exact le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1 + (↑(65536 : ℕ) : ℝ) * -(1 / 131072))
      (one_add_mul_le_pow (by norm_num) 65536)
  rw [← div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = (1 / 2 : ℝ) * x ^ 65536 := by rw [one_div, inv_mul_eq_div]
    _ ≤ (131071 / 131072 : ℝ) ^ 65536 * x ^ 65536 :=
      mul_le_mul_of_nonneg_right h₁ (pow_nonneg hx _)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h _

theorem lift_bounds (hm : 317 * n + 6000 ≤ 200 * m)
    {e : ZMod (P n) → ZMod (P n)} (he : Function.Bijective e)
    (X : Finset (ZMod (P n))) :
    (X.card / (P n : ℝ)) ^ 65536 ≤
      ((lifted m e X).card / ((2 ^ m : ℕ) : ℝ)) ^ 65536 * 2 ∧
    ((lifted m e X).card / ((2 ^ m : ℕ) : ℝ)) ^ 65536 ≤
      (X.card / (P n : ℝ)) ^ 65536 * 2 := by
  obtain ⟨h₁, h₂⟩ := bracket hm he X
  have hp : (0 : ℝ) < P n := by unfold P; positivity
  constructor
  · apply absorb (by positivity)
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h₁
  · apply absorb (by positivity)
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h₂

end

/-! ## Cyclic sumsets -/

variable {n m k i lo hi : ℕ} {R : ℕ → ℕ → Prop}
  {T : Finset (ZMod (P n))} {d u : ZMod (P n)}

/-- The nonnegative mesh index is clipped when a shift passes the first point. -/
theorem mesh_cdf_le (i k : ℕ) :
    cdf (6 - ((i - k : ℕ) : ℝ) / 512) ≤ shift ((k : ℝ) / 512) (cdf (6 - (i : ℝ) / 512)) := by
  rw [shift_cdf]
  apply cdf_strict.monotone
  have h : (i : ℝ) ≤ ↑(i - k) + (k : ℝ) := by
    exact_mod_cast (show i ≤ i - k + k by omega)
  linarith

/-- The unit and offset convert every displacement into a legal translation. -/
def Encodes (m : ℕ) (T : Finset (ZMod (P n))) (R : ℕ → ℕ → Prop)
    (u d : ZMod (P n)) : Prop :=
  ∀ x < 2 ^ m, ∀ y < 2 ^ m, R x y → d + u * ((y : ZMod (P n)) - x) ∈ T

theorem Encodes.neg (h : Encodes m T R u d) : Encodes m (-T) R (-u) (-d) := by
  intro x hx y hy hxy
  apply mem_neg'.mpr
  rw [neg_mul, ← neg_add, neg_neg]
  exact h _ hx _ hy hxy

private theorem Encodes.nonempty (h : Encodes m T R u d)
    (hr : Expands (shift ((k : ℝ) / 512)) (range (2 ^ m)) R) : T.Nonempty := by
  by_contra hT
  have he := hr _ (Subset.refl _) ∅ (empty_subset _) fun x hx y hy hxy =>
    (hT ⟨_, h x (mem_range.mp hx) y (mem_range.mp hy) hxy⟩).elim
  rw [card_range, div_self (by positivity), shift_one, card_empty, Nat.cast_zero, zero_div] at he
  exact (not_le_of_gt zero_lt_one) he

private theorem Encodes.expands (h : Encodes m T R u d)
    (hr : Expands (shift ((k : ℝ) / 512)) (range (2 ^ m)) R)
    (X : Finset (ZMod (P n))) :
    shift ((k : ℝ) / 512)
      ((lifted m (fun z => u * z) X).card / ((2 ^ m : ℕ) : ℝ)) ≤
      (lifted m (fun z => d + u * z) (X + T)).card / ((2 ^ m : ℕ) : ℝ) := by
  rw [← card_range (2 ^ m)]
  refine hr (lifted m (fun z => u * z) X) (filter_subset _ _)
    (lifted m (fun z => d + u * z) (X + T)) (filter_subset _ _) ?_
  intro x hx y hy hxy
  obtain ⟨hx₁, hx₂⟩ := mem_filter.mp hx
  have ht := h x (mem_range.mp hx₁) y (mem_range.mp hy) hxy
  exact mem_filter.mpr ⟨hy, mem_add.mpr ⟨_, hx₂, _, ht, by ring⟩⟩

/-- The one-set inequality, before Plünnecke's inequality distributes
the gain among the original summands. -/
theorem cyclic_growth (hm : 317 * n + 6000 ≤ 200 * m)
    (hr : Expands (shift ((k : ℝ) / 512)) (range (2 ^ m)) R)
    (hu : IsUnit u) (he : Encodes m T R u d)
    (hl : cdf (6 - (i : ℝ) / 512) ^ 65536 * 2 ^ lo ≤ 1)
    (hh : 1 ≤ cdf (6 - ((i - k : ℕ) : ℝ) / 512) ^ 65536 * 2 ^ hi)
    (X : Finset (ZMod (P n))) :
    X.card ^ 65536 * 2 ^ (lo - hi - 2) ≤ (X + T).card ^ 65536 ∨
      P n ^ 65536 * 2 ^ (lo - hi - 2) ≤ (X + T).card ^ 65536 * 2 ^ lo := by
  have h₁ : Function.Bijective (fun z => u * z) :=
    IsUnit.isUnit_iff_mulLeft_bijective.mp hu
  have h₂ : Function.Bijective (fun z => d + u * z) :=
    (Equiv.addLeft d).bijective.comp h₁
  have hsize : (lifted m (fun z => u * z) X).card ≤ 2 ^ m :=
    (card_filter_le _ _).trans_eq (card_range _)
  exact mesh_growth (a := (lifted m (fun z => u * z) X).card / ((2 ^ m : ℕ) : ℝ))
    (b := (lifted m (fun z => d + u * z) (X + T)).card / ((2 ^ m : ℕ) : ℝ))
    (p := cdf (6 - (i : ℝ) / 512)) (q := cdf (6 - ((i - k : ℕ) : ℝ) / 512))
    (w := 65536) (lo := lo) (hi := hi) (shift_shape (by positivity : 0 ≤ (k : ℝ) / 512))
    (NeZero.pos (P n)) (card_le_card_add_right (he.nonempty hr))
    ⟨by positivity, (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hsize)⟩
    (by positivity) ⟨cdf_pos _, (cdf_lt_one _).le⟩ (cdf_pos _).le
    (he.expands hr X) (mesh_cdf_le i k) hl hh
    (lift_bounds hm h₁ X).1 (lift_bounds hm h₂ (X + T)).2

end CollatzLocal.Narrow.Gauss
end
