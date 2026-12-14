module

public import Level.Count.Forecast.BudgetNair
public import Level.Count.Forecast.BudgetSmooth
public import Level.Count.Forecast.BudgetProject
public import Level.Count.Forecast.BudgetWords
public import Level.Count.Forecast.BudgetState
public import Level.Count.Lift.LiftBlock

/-!
# Preliminary long and short options

A relation realized by ten translated blocks controls the noise bill of
a short block. Average the comparison on the separate low slices before
forgetting their labels. No hypothesis on the shape of their laws is needed.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset Real FourRoute
open scoped Pointwise

variable {α : Type*} [Fintype α] [AddCommGroup α] [DecidableEq α]

/-- A common translate of ten copies contains all binary moves in one
adaptive 40-mark relation. The relation can depend on the low slice. -/
def LongLayout (T : Finset α) (a : α) : Prop :=
  ∃ (R : Fin (2 ^ 155) → Fin (2 ^ 155) → Prop) (z : α),
    (∀ i, ∃ j, R i j) ∧
    (∀ A B : Finset (Fin (2 ^ 155)), (∀ i ∈ A, ∀ j, R i j → j ∈ B) →
      BinaryCover 155 40 A.card B.card) ∧
    ∀ i j, R i j → z + j.val • a - i.val • a ∈ (10 : ℕ) • T

theorem cap_repeated {T : Finset α} (hT : T.Nonempty)
    {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (n : ℕ) :
    ((n + 1) • T).Nonempty ∧
      capacity ((n + 1) • T) p ≤ ((n : ℝ) + 1) * capacity T p := by
  induction n with
  | zero => simpa using hT
  | succ n ih =>
    rw [succ_nsmul]
    refine ⟨ih.1.add hT, (Joint.capacity_add ih.1 hT hp).trans ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left ih.2 _

theorem long_capacity {T : Finset α} (hT : T.Nonempty) {a : α}
    (h : LongLayout T a) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    143 * (ent (convolve p (interval a (2 ^ 155))) - ent p) ≤ 1790 * capacity T p := by
  obtain ⟨R, z, hR, hg, hm⟩ := h
  obtain ⟨ht, hc⟩ := cap_repeated hT hp 9
  have h' := exact_gain (by norm_num : (0 : ℝ) < 36 / 179) (by norm_num)
    (by positivity : 0 < (2 : ℕ) ^ 155) hR (long_polygon.growth hg) ht a z hm hp hs
  have hstep : (1 - 36 / 179) * (ent (convolve p (interval a (2 ^ 155))) - ent p) ≤
      (9 + 1) * capacity T p := h'.trans (by
    rw [Nat.cast_ofNat] at hc
    exact hc)
  have hscl := mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 179)
  rw [← mul_assoc, ← mul_assoc,
    show (179 : ℝ) * (1 - 36 / 179) = 143 by norm_num,
    show (179 : ℝ) * (9 + 1) = 1790 by norm_num] at hscl
  exact hscl

omit [DecidableEq α] in
private theorem convolve_shift (p w : α → ℝ) (z : α) :
    convolve (fun x => p (x - z)) w = fun x => convolve p w (x - z) := by
  funext x
  unfold convolve
  exact sum_congr rfl fun y _ => by rw [sub_right_comm]

/-- Here U is the law in each slice after the common dilation 2^278.
A short block plus 155 doublings also has this dilation. -/
theorem long_short {ι : Type*} [Fintype ι] {w : ι → ℝ} {T : ι → Finset α}
    {U : ι → α → ℝ} {a : α}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hp : ∀ i x, 0 ≤ U i x)
    (hU : ∀ i, ∑ x, U i x = 1) (hT : ∀ i, (T i).Nonempty)
    (hl : ∀ i, LongLayout (T i) a) (z : ι → α) :
    ∃ (V : ι → α → ℝ) (M : ι → α → α → ℝ),
      (∀ i, Transport (fun x y => y - x ∈ T i) (U i) (V i) (M i)) ∧
      (∀ i x, 0 ≤ V i x) ∧ (∀ i, ∑ y, V i y = 1) ∧
      let Y := mix w (fun i x => U i (x - z i))
      143 * (ent (convolve Y (interval a (2 ^ 155))) - ent Y) ≤
        1790 * (ent (mix w V) - ∑ i, w i * ent (U i)) := by
  choose V M ht _ he using fun i => exists_capacity (hT i) (hp i)
  have hV (i) := (ht i).output_nonneg
  refine ⟨V, M, ht, hV, fun i => (ht i).output_sum (hU i), ?_⟩
  let p := fun i x => U i (x - z i)
  have hmix := convolve_gain_mix (interval_nonneg a (2 ^ 155))
    (sum_interval a (by positivity : 0 < (2 : ℕ) ^ 155)) (r := p) hw (fun i _ => hp i _)
  have hnext (i : ι) : 143 * (ent (convolve (p i) (interval a (2 ^ 155))) - ent (p i)) ≤
      1790 * (ent (V i) - ent (U i)) := by
    have h := long_capacity (hT i) (hl i) (hp i) (hU i)
    rw [he i] at h
    unfold p
    rw [convolve_shift, ent_shift, ent_shift]
    exact h
  have hall := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hnext i) (hw i)
  simp only [mul_left_comm (w _) 143, mul_left_comm (w _) 1790] at hall
  rw [← mul_sum, ← mul_sum] at hall
  have hVsum : (∑ i, w i * (ent (V i) - ent (U i))) =
      (∑ i, w i * ent (V i)) - ∑ i, w i * ent (U i) := by
    simp only [mul_sub, sum_sub_distrib]
  rw [hVsum] at hall
  change 143 * (ent (convolve (mix w p) (interval a (2 ^ 155))) - ent (mix w p)) ≤ _
  linarith only [hmix, hall, ent_mix_ge hw hs hV]

end CollatzLocal.Narrow

/-!
# Entropy of an active 13-letter block

Reduce integral shifts to the remaining ternary coordinate. All short
active widths use the same power exponent as the full width. The signed
carry bound is established over the integers before this reduction.
-/

namespace CollatzLocal.Narrow.Block

open Finset Real FourRoute FourRoute.Smooth CollatzLocal.Fold
open CollatzPosDens.Level.FixedTime

variable {n m D z y : ℕ}

noncomputable def translations (n D z y : ℕ) : Finset (Coord n) := by
  classical
  exact univ.filter fun v => ∃ t : ℤ, Shift D z y t ∧ (t : Coord n) = v

theorem Shift.mem {a : ℤ} (h : Shift D z y a) (n : ℕ) :
    (a : Coord n) ∈ translations n D z y := by
  classical
  exact mem_filter.mpr ⟨mem_univ _, a, h, rfl⟩

/-- Each translation represents a binary inverse word with the exact
duration and 13 odd steps at the required precision. -/
theorem physical {t : Coord n} (hn : 1 ≤ n) (ht : t ∈ translations n D z y)
    {X Y : ℕ} (he : (Y : Coord n) = 2 ^ D * X + t) :
    ∃ w : BWord, w.length = D ∧ ones w = 13 ∧
      numerator w + 3 ^ 13 * (y + 3 * Y) ≡
        2 ^ D * (z + 3 ^ 14 * X) [MOD 3 ^ (n + 13)] := by
  classical
  obtain ⟨_, a, ⟨w, hw, ho, ha⟩, rfl⟩ := mem_filter.mp ht
  refine ⟨w, hw, ho, ?_⟩
  have hc : (Y : ℤ) ≡ (2 : ℤ) ^ D * X + a [ZMOD ((3 ^ (n - 1) : ℕ) : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    push_cast
    exact he
  have h := (hc.mul_left' (c := (3 : ℤ) ^ 14)).add_left
    ((numerator w : ℤ) + 3 ^ 13 * y)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, show 14 + (n - 1) = n + 13 by omega] at h
  apply Int.natCast_modEq_iff.mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  convert h using 1
  · ring
  · linear_combination -ha

private theorem carry {t t₀ H H₀ x x' : ℤ}
    (h : Small m z y t H) (h₀ : Small m z y t₀ H₀)
    (hm : H ≡ -(3 : ℤ) ^ 14 * (x' - x) [ZMOD (2 : ℤ) ^ m])
    (hm₀ : H₀ ≡ 0 [ZMOD (2 : ℤ) ^ m])
    (hx : 0 ≤ x) (hx' : x < 2 ^ m) (hy : 0 ≤ x') (hy' : x' < 2 ^ m) :
    ∃ c : ℤ, x + t - t₀ = x' + 2 ^ m * c ∧ |c| < 2 ^ 73 := by
  obtain ⟨_, hH, hh, he⟩ := h
  obtain ⟨_, hH₀, hh₀, he₀⟩ := h₀
  have hl : (3 : ℤ) ^ 14 * (t - t₀) = H₀ - H := by linarith only [he, he₀]
  have hmod : (3 : ℤ) ^ 14 * (t - t₀) ≡ 3 ^ 14 * (x' - x) [ZMOD (2 : ℤ) ^ m] := by
    rw [hl]
    simpa only [zero_sub, neg_mul, neg_neg] using hm₀.sub hm
  have hd := hmod.symm.dvd
  rw [← mul_sub] at hd
  have hcop : IsCoprime ((2 : ℤ) ^ m) (3 ^ 14) := by
    apply IsCoprime.pow_left
    apply IsCoprime.pow_right
    exact ⟨-1, 1, by norm_num⟩
  obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_left hd
  refine ⟨c, by linarith only [hc], ?_⟩
  have hdiff : |t - t₀| ≤ (2 : ℤ) ^ (m + 72) := by
    rw [abs_le]
    omega
  rw [pow_add, abs_le] at hdiff
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2 : ℤ) ^ m by positivity)
  rw [show (2 : ℤ) ^ m * |c| = |2 ^ m * c| by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℤ) ^ m)], ← hc, abs_lt]
  constructor <;> omega

theorem realized (h₅ : Header.Full 91 5 14) (h₆ : Header.Full 60 6 14)
    (hz : ¬3 ∣ z) (y m n : ℕ) :
    Realized (MarkRelation m 8 (-(3 : ℤ) ^ 14) coeff)
      (translations n (m + 91) z y) 1 (2 ^ m) (2 ^ 73) := by
  have hnil : Route.Moment.Marks coeff m 0 0 := ⟨fun _ => 0, by simp⟩
  obtain ⟨t₀, H₀, h₀, hm₀⟩ := encode h₅ h₆ hz y (by decide) hnil
  refine ⟨_, h₀.1.mem n, ?_⟩
  intro x x' h
  obtain ⟨j, hj, w, hw, he⟩ := h
  obtain ⟨t, H, ht, hm⟩ := encode h₅ h₆ hz y hj hw
  obtain ⟨c, hc, hb⟩ := carry ht h₀ (hm.trans he) hm₀
    (by positivity) (by exact_mod_cast x.isLt) (by positivity) (by exact_mod_cast x'.isLt)
  refine ⟨_, ht.1.mem n, c, ?_, by exact_mod_cast hb⟩
  rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, zsmul_eq_mul, mul_comm (c : Coord n)]
  have ha := congrArg (fun v : ℤ => (v : Coord n)) hc
  push_cast at ha
  exact ha

theorem gain (h₅ : Header.Full 91 5 14) (h₆ : Header.Full 60 6 14)
    {s t M : ℕ} (hs : 0 < s) (hg : CubeGain D 8 s t) (hm : m ≤ D)
    (hz : ¬3 ∣ z) (y : ℕ) (hM : 2 ^ 134 ≤ M)
    (hsize : log (Fintype.card (Coord n)) ≤ 19020)
    {p : Coord n → ℝ} (hp : ∀ x, 0 ≤ p x) (hP : ∑ x, p x = 1) :
    ((t : ℝ) / (s + t)) *
      (ent (convolve (convolve p (interval (2 ^ m) M)) (interval 1 (2 ^ m))) -
        ent (convolve p (interval (2 ^ m) M))) ≤
      capacity (translations n (m + 91) z y) p + log 2 / 16000 := by
  have ho (i : ℕ) : Odd (coeff i) := Odd.pow (by decide : Odd (3 : ℤ))
  have hρ : (s : ℝ) / (s + t) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  have he : (t : ℝ) / (s + t) = 1 - (s : ℝ) / (s + t) := by
    field_simp
    ring
  rw [he]
  exact active_gain (by positivity) hρ (by positivity) mark_neighbor
    (hg.short hm (by decide +kernel : Odd (-(3 : ℤ) ^ 14)) ho)
    (realized h₅ h₆ hz y m n) hM hsize hp hP

end CollatzLocal.Narrow.Block

/-!
# A normalized entropy transition preserves failure

Each low slice has its own transport. A positive entry of the mixed
output has an admissible inverse word from a positive input.
-/

namespace CollatzLocal.Narrow.Sweep

open Finset Real FourRoute
open FourRoute.Sweep (scaled scaled_nonneg sum_scaled scaleEquiv scaleEquiv_apply)
open Block (Coord translations)

variable {G : Finset ℕ} {n e i D : ℕ}

private theorem pick_positive {α : Type*} [Fintype α] {f : α → ℝ}
    (h : 0 < ∑ x, f x) : ∃ x, 0 < f x := by
  by_contra! hn
  exact h.not_ge (sum_nonpos fun x _ => hn x)

private theorem mixed_mass {ι α : Type*} [Fintype ι] [Fintype α]
    {w : ι → ℝ} {V : ι → α → ℝ} (hw : ∀ v, 0 ≤ w v) (hws : ∑ v, w v = 1)
    (hv : ∀ v y, 0 ≤ V v y) (hs : ∀ v, ∑ y, V v y = 1) :
    (∀ y, 0 ≤ mix w V y) ∧ (∑ y, mix w V y = 1) ∧
      ∀ y, 0 < mix w V y → ∃ v, 0 < w v ∧ 0 < V v y := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    unfold mix
    exact sum_nonneg fun v _ => mul_nonneg (hw v) (hv v y)
  · unfold mix
    rw [sum_comm]
    simp_rw [← mul_sum, hs, mul_one]
    exact hws
  intro y hy
  obtain ⟨v, hpos⟩ := pick_positive (f := fun j => w j * V j y) hy
  exact ⟨v, pos_of_mul_pos_left hpos (hv v y), pos_of_mul_pos_right hpos (hw v)⟩

/-- Every admissible output is still a failure at the remaining budget. -/
theorem move {p : Coord (n + 13) → ℝ} {w : Fin 1594323 → ℝ}
    {A V : Fin 1594323 → Coord n → ℝ} {M : Fin 1594323 → Coord n → Coord n → ℝ}
    (hn : 2400 ≤ n) (he : D ≤ e) (_hi : i = 1 ∨ i = 2)
    (hm : ∀ x, 0 < p x → ¬ Routed G 2400 (n + 13 - 2400) e (i + 3 * x.val))
    (hw : ∀ v, 0 ≤ w v) (hws : ∑ v, w v = 1) (ha : ∀ v, ∑ x, A v x = 1)
    (hp : ∀ v x, 0 < w v → 0 < A v x → 0 < p (pack v x))
    (ht : ∀ v, Transport (α := Coord n) (fun x y => y - x ∈ translations n D (i + 3 * v.val) 1)
      (scaled n D (A v)) (V v) (M v)) :
    State G n (e - D) (mix w V) := by
  have hv (v) := (ht v).output_nonneg
  have hs (v) := (ht v).output_sum ((sum_scaled n D _).trans (ha v))
  obtain ⟨hmix, hsum, hpos⟩ := mixed_mass hw hws hv hs
  refine ⟨hmix, hsum, 1, Or.inl rfl, ?_⟩
  intro y hy hroute
  obtain ⟨v, hwv, hyv⟩ := hpos y hy
  rw [← (ht v).col y] at hyv
  obtain ⟨a, hmvy⟩ := pick_positive (α := Coord n) (f := fun a => M v a y) hyv
  let x : Coord n := (scaleEquiv n D).symm a
  have hx : 0 < A v x := hmvy.trans_le ((ht v).le_row a y)
  have hax : 2 ^ D * x = a := (scaleEquiv n D).apply_symm_apply a
  have hc : (y.val : Coord n) = 2 ^ D * (x.val : Coord n) + (y - a) := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hax]
    abel
  have hword := Block.physical (n := n) (by omega) ((ht v).positive_edge hmvy) hc
  have hlink : LiftReplay.Link (2400 + (n - 2400)) 13 D
      (i + 3 * (pack v x).val) (1 + 3 * y.val) := by
    rw [show 2400 + (n - 2400) = n by omega, pack_val (n := n) (by omega),
      show i + 3 * (v.val + 1594323 * x.val) = i + 3 * v.val + 3 ^ 14 * x.val by omega]
    exact hword
  have hh := hlink.attach hroute
  rw [Nat.sub_add_cancel he, show n - 2400 + 13 = n + 13 - 2400 by omega] at hh
  exact hm _ (hp v x hwv hx) hh

end CollatzLocal.Narrow.Sweep

/-!
# Two choices on a common law

On the same low slice either optimize a 278-slot block or apply a single
123-slot translation. Scaling the latter by 2^155 aligns the two input
coordinates exactly. The cost of the initial noise is then bounded by
the deficit decrease of the long block.
-/

namespace CollatzLocal.Narrow.Sweep

open Finset FourRoute Real
open FourRoute.Sweep (scaled scaled_nonneg sum_scaled ent_scaled scaled_mul scaled_scaled
  scaleEquiv scaleEquiv_apply)
open Block (Coord translations)
open CollatzLocal.Fold

variable {n e : ℕ} {G : Finset ℕ}

private theorem deterministic {T : Finset (Coord n)} {z : Coord n} (hz : z ∈ T)
    {p : Coord n → ℝ} (hp : ∀ x, 0 ≤ p x) :
    Transport (fun x y => y - x ∈ T) p (fun y => p (y - z))
      (fun x y => if y - z = x then p x else 0) := by
  classical
  constructor
  · intro x y
    split
    · exact hp _
    · exact le_rfl
  · intro x
    rw [← Equiv.sum_comp (Equiv.addRight z)]
    simp
  · intro y
    simp
  · intro x y hxy
    exact ite_eq_right fun h => hxy (by rwa [← h, sub_sub_cancel])

private theorem scaled_short {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (A : ι → ZMod (Route.P n) → ℝ) (z : ι → ZMod (Route.P n)) :
    scaled n 155 (mix w (fun v y => scaled n 123 (A v) (y - z v))) =
      mix w (fun v y => scaled n 278 (A v) (y - 2 ^ 155 * z v)) := by
  funext x
  obtain ⟨y, rfl⟩ := (scaleEquiv n 155).surjective x
  rw [scaleEquiv_apply, scaled_mul]
  unfold mix
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← mul_sub, show 278 = (123 : ℕ) + 155 by rfl, ← scaled_scaled, scaled_mul]

theorem log_next (hn : 1 ≤ n) :
    log ((3 : ℝ) ^ (n + 13 - 1)) = log 1594323 + log (3 ^ (n - 1)) := by
  have h : (3 : ℝ) ^ (n + 13 - 1) = 1594323 * 3 ^ (n - 1) := by
    exact_mod_cast size_next hn
  rw [h, log_mul (by positivity) (by positivity)]

private theorem initial_charge {p q m a x h : ℝ} (r : ℝ)
    (he : p ≤ m + a) (hg : 143 * (x - q) ≤ 1790 * (h - a)) :
    143 * (65536 * (x - q)) ≤ 1790 * (65536 * (m + r - p) - 65536 * (r - h)) := by
  linarith only [he, hg]

theorem preliminary
    (h₅ : Header.Full 91 5 14) (h₆ : Header.Full 60 6 14)
    (hl : ∀ {z : ℕ}, ¬3 ∣ z → ∀ y n : ℕ, LongLayout (translations n 278 z y) 1)
    {p : Coord (n + 13) → ℝ} (hn : 2400 ≤ n) (he : 278 ≤ e) (hs : State G (n + 13) e p) :
    ∃ a b, State G n (e - 278) a ∧ State G n (e - 123) b ∧ loss b ≤ loss p ∧
      143 * noise b 155 ≤ 1790 * (loss p - loss a) := by
  classical
  obtain ⟨i, hi, hm⟩ := hs.miss
  obtain ⟨w, A, hw, hws, ha, has, _, hp, hent⟩ :=
    split_law (n := n) (by omega) hs.nn hs.sum
  let low (v : Fin 1594323) := i + 3 * v.val
  have hz (v) : ¬3 ∣ low v := by unfold low; omega
  have hnz (v) (m : ℕ) : (translations n (m + 91) (low v) 1).Nonempty := by
    obtain ⟨z, h, _⟩ := Block.realized h₅ h₆ (hz v) 1 m n
    exact ⟨z, h⟩
  choose z hz' using (fun v => hnz v 32)
  let U (v) : Coord n → ℝ := scaled n 278 (A v)
  have hu (v) : ∑ x, U v x = 1 := (sum_scaled n 278 _).trans (has v)
  obtain ⟨V, M, ht, _, _, hnoise⟩ := long_short (α := Coord n) (U := U) hw hws
    (fun v => scaled_nonneg (n := n) 278 (ha v)) hu (fun v => hnz v 187)
    (fun v => hl (hz v) 1 n) (fun v => 2 ^ 155 * z v)
  let W := fun v (y : Coord n) => scaled n 123 (A v) (y - z v)
  let N := fun v (x y : Coord n) => if y - z v = x then scaled n 123 (A v) x else 0
  have hsht : State G n (e - 123) (mix w W) :=
    move (n := n) (D := 123) (V := W) (M := N) hn (by omega) hi hm hw hws has hp
      (fun v => deterministic (n := n) (hz' v) (scaled_nonneg (n := n) 123 (ha v)))
  have hlong : State G n (e - 278) (mix w V) :=
    move (n := n) hn he hi hm hw hws has hp ht
  have hbase : (∑ v, w v * ent (A v)) ≤ ent (mix w W) := by
    have h := ent_mix_ge (p := W) hw hws (fun v x =>
      scaled_nonneg (n := n) 123 (ha v) (x - z v))
    apply le_of_eq_of_le _ h
    refine sum_congr rfl fun v _ => ?_
    have he : ent (W v) = ent (A v) :=
      (ent_shift (α := Coord n) (scaled n 123 (A v)) (z v)).trans (ent_scaled n 123 (A v))
    rw [he]
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hn' := log_next (n := n) (by omega)
  refine ⟨_, _, hlong, hsht, ?_, ?_⟩
  · rw [loss, loss, hn']
    apply div_le_div_of_nonneg_right _ hlog.le
    linarith only [hbase, hent]
  let Y := mix w (fun v (y : Coord n) => U v (y - 2 ^ 155 * z v))
  have hres : scaled n 155 (mix w W) = Y := scaled_short (n := n) w A z
  have hgain : 143 * (ent (convolve (scaled n 155 (mix w W)) (interval 1 (2 ^ 155))) -
      ent (mix w W)) ≤ 1790 * (ent (mix w V) - ∑ v, w v * ent (U v)) := by
    have hy : ent Y = ent (mix w W) :=
      (congrArg (fun p : Coord n → ℝ => ent p) hres.symm).trans (ent_scaled _ _ _)
    rw [hres, ← hy]
    exact hnoise
  have hsum : (∑ v, w v * ent (U v)) = ∑ v, w v * ent (A v) := by
    exact sum_congr rfl fun v _ => congrArg (fun a => w v * a) (ent_scaled n 278 (A v))
  rw [hsum] at hgain
  rw [noise, loss, loss, hn', ← sub_div, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hlog]
  exact initial_charge _ hent hgain

end CollatzLocal.Narrow.Sweep
end
