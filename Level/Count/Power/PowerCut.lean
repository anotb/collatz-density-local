module

public import Level.Five.KrawCombine
public import Level.Five.PrefixCrestMean
public import Level.Five.KrawMoment
public import Level.Five.MediumUpperRow
public import Level.Five.PrefixCrestLive

/-!
# A weighted estimate using short intervals in the dyadic orbit

Cauchy on pairs of a Walsh degree and a count leaves one nonnegative
kernel in the count. A local energy estimate is needed only for the
first few degrees. The remaining degrees can use the old Parseval bound.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset Five Five.Kraw
noncomputable section

variable {r M : ℕ} {E W : ℕ → ℝ}

def OrbitBound (r M : ℕ) (E : ℕ → ℝ) : Prop :=
  ∀ b : ZMod (2 ^ (r + 1)), IsUnit b → ∀ i ≤ r,
    ∑ l ∈ range (M + 1), ‖U r i (b * 3 ^ l)‖ ^ 2 ≤ E i

structure OrbitWeights (r : ℕ) (E W : ℕ → ℝ) : Prop where
  pos : ∀ i ≤ r, 0 < W i
  total : ∑ i ∈ range (r + 1), E i / W i ≤ 4

def orbitKernel (r M : ℕ) (W : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ i ∈ range (r + 1), W i * Tilt.D M (i + 1) l ^ 2

theorem OrbitBound.mono (h : OrbitBound r M E) {N : ℕ} (hn : N ≤ M) : OrbitBound r N E := by
  intro b hb i hi
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hn))
    (fun l _ _ => sq_nonneg _)).trans (h b hb i hi)

theorem OrbitWeights.nonneg (h : OrbitWeights r E W) (M l : ℕ) :
    0 ≤ orbitKernel r M W l :=
  sum_nonneg fun i hi => mul_nonneg (h.pos i (mem_range_succ_iff.mp hi)).le (sq_nonneg _)

theorem orbit_kernel_bound (h : OrbitBound r M E) (w : OrbitWeights r E W)
    (hm : r + 1 ≤ M) {b : ZMod (2 ^ (r + 1))} (hb : IsUnit b)
    {f : ℕ → ℂ} {g : ℕ → ℝ} (hf : ∀ l ≤ M, ‖f l‖ ^ 2 ≤ g l) :
    ‖suffixSum M r b f‖ ^ 2 ≤ ∑ l ∈ range (M + 1), orbitKernel r M W l * g l := by
  let S := range (r + 1) ×ˢ range (M + 1)
  let u (p : ℕ × ℕ) := ‖U r p.1 (b * 3 ^ p.2)‖ / √(W p.1)
  let v (p : ℕ × ℕ) := √(W p.1) * |Tilt.D M (p.1 + 1) p.2| * ‖f p.2‖
  have hu : ∑ p ∈ S, u p ^ 2 ≤ 4 := by
    unfold S
    rw [sum_product]
    refine le_trans ?_ w.total
    refine sum_le_sum fun i hi => ?_
    have hp := w.pos i (mem_range_succ_iff.mp hi)
    simp only [u,div_pow, Real.sq_sqrt hp.le, ← sum_div]
    exact div_le_div_of_nonneg_right (h b hb i (mem_range_succ_iff.mp hi)) hp.le
  have hv : ∑ p ∈ S, v p ^ 2 ≤ ∑ l ∈ range (M + 1), orbitKernel r M W l * g l := by
    unfold S
    rw [sum_product, sum_comm]
    refine sum_le_sum fun l hl => ?_
    rw [orbitKernel, sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hp := w.pos i (mem_range_succ_iff.mp hi)
    simp only [v,mul_pow,sq_abs,Real.sq_sqrt hp.le]
    exact mul_le_mul_of_nonneg_left (hf l (mem_range_succ_iff.mp hl))
      (mul_nonneg hp.le (sq_nonneg _))
  have hc : 2 * ‖suffixSum M r b f‖ ≤ ∑ p ∈ S, u p * v p := by
    unfold S
    rw [sum_product, sum_comm, suffixSum, countMass_group]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [norm_mul, countMass_eq hm l hb, norm_mul, norm_inv, Complex.norm_ofNat,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans_eq ?_
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hw := Real.sqrt_pos.mpr (w.pos i (mem_range_succ_iff.mp hi))
    simp only [u,v,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hw.ne']
  have hc' := (pow_le_pow_left₀ (by positivity) hc 2).trans
    ((sum_mul_sq_le_sq_mul_sq S u v).trans
      (mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)))
  rw [mul_pow] at hc'
  linarith only [hc']

variable {ι : Type*} {S : Finset ι} {z c : ι → ℝ}

def orbitMoment (M : ℕ) (W : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ l ∈ range (M + 1), orbitKernel 15 M W l * (x ^ 2) ^ l

theorem orbit_moment_bound (h : OrbitBound 15 M E) (w : OrbitWeights 15 E W)
    (hm : 16 ≤ M) {b : ZMod (2 ^ 16)} (hb : IsUnit b)
    (hc : ∀ i ∈ S, 0 ≤ c i) {v : ι → ℝ}
    (hv : ∀ i ∈ S, orbitMoment M W (z i) ≤ v i)
    (j : ℕ) {f : ℕ → ℂ}
    (hf : ∀ l ≤ M, ‖f l‖ ^ 2 ≤ ∑ i ∈ S, c i * (z i ^ 2) ^ (j + l)) :
    ‖suffixSum M 15 b f‖ ^ 2 ≤ ∑ i ∈ S, c i * v i * (z i ^ 2) ^ j := by
  refine (orbit_kernel_bound h w hm hb hf).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  calc
    _ = c i * (z i ^ 2) ^ j * orbitMoment M W (z i) := by
      rw [orbitMoment, mul_sum]
      exact sum_congr rfl fun l _ => by rw [pow_add]; ring
    _ ≤ _ := by
      rw [mul_right_comm (c i) (v i)]
      exact mul_le_mul_of_nonneg_left (hv i hi)
        (mul_nonneg (hc i hi) (pow_nonneg (sq_nonneg _) _))

open Five.Marked

theorem power_avg_exp (n : ℕ) (x : ℝ) :
    avg n (fun j => x ^ j) = ((1+x)/2) ^ n := by
  rw [avg_words, weight_sum, div_pow]

theorem power_avg_cauchy {t : ℝ} (ht : 0 < t) (n : ℕ) (F : ℕ → ℝ) :
    avg n F ^ 2 ≤ avg n (fun j => t ^ j) * avg n (fun j => F j ^ 2 / t ^ j) := by
  let a (j : ℕ) := √(Swap.p n j * t ^ j)
  let b (j : ℕ) := √(Swap.p n j / t ^ j) * F j
  have hp (j : ℕ) : 0 ≤ Swap.p n j := by unfold Swap.p; positivity
  have hab (j : ℕ) : a j * b j = Swap.p n j * F j := by
    have hs : Swap.p n j * t ^ j * (Swap.p n j / t ^ j) = Swap.p n j ^ 2 := by
      field_simp
    dsimp only [a,b]
    rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hp _) (pow_pos ht _).le), hs,
      Real.sqrt_sq (hp _)]
  have ha (j : ℕ) : a j ^ 2 = Swap.p n j * t ^ j :=
    Real.sq_sqrt (mul_nonneg (hp _) (pow_pos ht _).le)
  have hb (j : ℕ) : b j ^ 2 = Swap.p n j * (F j ^ 2 / t ^ j) := by
    dsimp only [b]
    rw [mul_pow,Real.sq_sqrt (div_nonneg (hp _) (pow_pos ht _).le)]
    ring
  simpa only [avg,hab,ha,hb] using sum_mul_sq_le_sq_mul_sq (range (n+1)) a b

def orbitTilt (t x : ℝ) : ℝ := ((1+t)/2) * ((1+x^2/t)/2)

theorem orbit_average {t : ℝ} (ht : 0 < t) (n : ℕ) {F : ℕ → ℝ}
    (h : ∀ j ≤ n, F j ^ 2 ≤ ∑ i ∈ S, c i * (z i ^ 2) ^ j) :
    avg n F ≤ √(∑ i ∈ S, c i * orbitTilt t (z i) ^ n) := by
  apply Real.le_sqrt_of_sq_le
  refine (power_avg_cauchy ht n F).trans ?_
  rw [power_avg_exp]
  refine (mul_le_mul_of_nonneg_left
    (avg_mono (g := fun j => (∑ i ∈ S, c i * (z i ^ 2) ^ j) / t ^ j)
      (fun j hj => div_le_div_of_nonneg_right (h j hj) (pow_pos ht _).le))
    (by positivity)).trans_eq ?_
  have he : avg n (fun j => (∑ i ∈ S, c i * (z i ^ 2) ^ j) / t ^ j) =
      ∑ i ∈ S, c i * ((1+(z i)^2/t)/2)^n := by
    simp only [avg,sum_div,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← power_avg_exp, ← avg_mul, avg]
    exact sum_congr rfl fun j _ => by rw [div_pow]; ring
  rw [he,mul_sum]
  exact sum_congr rfl fun i _ => by rw [orbitTilt,mul_pow]; ring

end
end CollatzLocal.Narrow
end

/-!
# Binomial envelopes for the rectangular comparison

Increasing the length increases the chance of crossing a fixed count.
For the stopped angular error the opposite monotonicity holds by the
two possible continuations of each prefix.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset Five Five.Marked Five.Medium
noncomputable section

def powerDrift (k M i : ℕ) : ℝ := 11 / 14 * M * 3 ^ i / 2 ^ k

def powerDrop (s : ℕ) (i : ℕ) : ℝ := if s ≤ i then 1 else 0

theorem powerDrop_nonneg (s i : ℕ) : 0 ≤ powerDrop s i := by
  unfold powerDrop
  split <;> norm_num

def powerStop (D : ℝ) (M k i : ℕ) : ℝ := min (1 / D) (powerDrift k M i)

theorem power_succ (k : ℕ) (F : ℕ → ℝ) :
    avg (k+1) F = avg k (fun j => (F j + F (j+1))/2) := by
  rw [← avg_pair k 1 F]
  congr 1
  funext j
  norm_num [avg, Swap.p, sum_range_succ]
  <;> ring

theorem powerDrop_mono {d s n m : ℕ} (hd : d ≤ s) (hn : n ≤ m) :
    avg n (powerDrop s) ≤ avg m (powerDrop d) := by
  refine le_trans (b := avg n (powerDrop d)) (avg_mono (fun j _ => ?_)) ?_
  · unfold powerDrop
    split_ifs <;> first | omega | norm_num
  induction m, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [power_succ]
    refine ih.trans (avg_mono fun j _ => ?_)
    have h : powerDrop d j ≤ powerDrop d (j+1) := by
      unfold powerDrop
      split_ifs <;> first | omega | norm_num
    linarith only [h]

theorem powerStop_anti (D : ℝ) (M : ℕ) : Antitone (fun k => avg k (powerStop D M k)) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [power_succ]
  refine avg_mono fun i _ => ?_
  rw [powerStop, powerStop, powerStop]
  apply le_min
  · linarith only [min_le_left (1 / D) (powerDrift (k+1) M i),
      min_le_left (1 / D) (powerDrift (k+1) M (i+1))]
  have hh : (powerDrift (k+1) M i + powerDrift (k+1) M (i+1)) / 2 =
      powerDrift k M i := by
    simp only [powerDrift, pow_succ]
    ring
  exact (div_le_div_of_nonneg_right
    (add_le_add (min_le_right _ _) (min_le_right _ _)) (by norm_num)).trans_eq hh

def powerRatio (n j : ℕ) : ℝ := ((j : ℝ) + 1) / ((2 * j + 1-n : ℕ) : ℝ)

def powerTailCost (n j : ℕ) : ℝ := powerRatio n j * Swap.p n j

private theorem powerRatio_valid {n j : ℕ} (hj : j ≤ n) (h : n < 2 * j + 1) :
    1 ≤ powerRatio n j ∧ powerRatio n j * ((n - j : ℕ) : ℝ) * 1 ≤
      (powerRatio n j - 1) * ((j : ℝ)+1) := by
  have hp : (0 : ℝ) < ((2 * j + 1-n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [powerRatio]
  constructor
  · rw [le_div_iff₀ hp, one_mul]
    exact_mod_cast (show 2 * j + 1-n ≤ j+1 by omega)
  rw [mul_one, div_mul_eq_mul_div, div_sub_one hp.ne', div_mul_eq_mul_div]
  apply le_of_eq
  rw [Nat.cast_sub hj, Nat.cast_sub h.le, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat]
  ring

theorem powerDrop_upper (n j : ℕ) (h : n < 2 * j + 1) :
    avg n (powerDrop j) ≤ powerTailCost n j := by
  by_cases hj : j ≤ n
  · obtain ⟨h₁,h₂⟩ := powerRatio_valid hj h
    have ht := atom_tail zero_le_one h₁ h₂
    simpa only [avg, powerDrop, powerTailCost, atom, one_pow, mul_one, mul_ite, mul_zero] using ht
  have hz : avg n (powerDrop j) = 0 := by
    rw [avg]
    exact sum_eq_zero fun k hk => by
      have : k ≤ n := mem_range_succ_iff.mp hk
      rw [powerDrop, ite_eq_right (by omega : ¬ j ≤ k), mul_zero]
  rw [hz,powerTailCost,powerRatio,Swap.p]
  positivity

def powerStopCost (D : ℝ) (M k j : ℕ) : ℝ :=
  Swap.p k j * (2 * powerDrift k M j + (powerRatio k j - 1) / D)

theorem powerStop_upper {D : ℝ} (hD : 0 < D) {M k j : ℕ} (hj : j ≤ k)
    (hr : k < 2 * j + 1) (hl : 5 * j ≤ 3 * (k + 1)) :
    avg k (powerStop D M k) ≤ powerStopCost D M k j := by
  have ht : 2 * (j : ℝ) ≤ ((k-j+1 : ℕ) : ℝ) * 3 := by
    exact_mod_cast (show 2*j ≤ (k-j+1)*3 by omega)
  have h₁ := atom_head (by norm_num : (0 : ℝ) < 3) hj ht
  obtain ⟨ha,hb⟩ := powerRatio_valid hj hr
  have h₂ := atom_tail_strict zero_le_one ha hb
  let C : ℝ := 11 / 14 * M / 2 ^ k
  have hp : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ i ∈ range (k+1), ((if i ≤ j then atom k 3 i else 0) * C +
        (if j < i then atom k 1 i else 0) * (1 / D)) := by
      rw [avg]
      refine sum_le_sum fun i _ => ?_
      rcases le_or_gt i j with hi | hi
      · rw [ite_eq_left hi,ite_eq_right hi.not_gt,zero_mul,add_zero]
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _)
          (by unfold Swap.p; positivity : 0 ≤ Swap.p k i)).trans_eq ?_
        unfold C
        rw [atom, powerDrift]
        ring
      rw [ite_eq_right hi.not_ge, ite_eq_left hi, zero_mul, zero_add, atom, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by unfold Swap.p; positivity)
    _ ≤ 2 * atom k 3 j * C + (powerRatio k j - 1) * atom k 1 j * (1 / D) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right h₁ hp)
        (mul_le_mul_of_nonneg_right h₂ (by positivity))
    _ = _ := by
      unfold atom powerStopCost powerDrift C
      rw [one_pow]
      ring

end
end CollatzLocal.Narrow
end

/-!
# A fixed final block with a choice at the first cut

At the prefix count, choose the cheaper of stopping and paying for the
real phase replacement. The dyadic term and the exhausted count tail
are always included. A separate tail covers prefixes that have already
consumed too many trits to use the stopping estimate.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked Binary
noncomputable section

variable {s u k M : ℕ} {x : ResidueGroup s} {a : ℤ} {P : ℝ} {f : ℕ → ℂ}
variable {ι : Type*} {S : Finset ι} {c v z : ι → ℝ} {E W : ℕ → ℝ}

def powerHead (S : Finset ι) (c v z : ι → ℝ) (i : ℕ) : ℝ :=
  √(∑ r ∈ S, c r * v r * (z r ^ 2) ^ i)

theorem orbit_cut (h : OrbitBound 15 M E) (w : OrbitWeights 15 E W)
    (hm : 16 ≤ M) (hn : k + M = u + 16)
    (hx : x = 2 ^ u * (a : ResidueGroup s)) (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    (hf : Bounded f) (hP : 0 ≤ P)
    (hc : ∀ r ∈ S, 0 ≤ c r) (hv : ∀ r ∈ S, orbitMoment M W (z r) ≤ v r)
    (hreg : ∀ j, j < s → (P * price s (k + M) j x f) ^ 2 ≤
      ∑ r ∈ S, c r * (z r ^ 2) ^ j) {i : ℕ} (hi : i ≤ k) (hi' : i < s) :
    P * price s k i x f ≤ powerHead S c v z i + P * powerDrift k M i +
      P * avg M (fun l => powerDrop s (i+l)) := by
  obtain ⟨t, ht⟩ : (part k i).Nonempty := card_pos.mp (by
    rw [part, bin_card]
    exact Nat.choose_pos hi)
  obtain ⟨ht, he⟩ := mem_filter.mp ht
  have ht' := mem_allWords.mp ht
  subst i
  let T : Set ℕ := {l | ones t + l < s}
  let G := T.indicator (fun l => scaled s (k + M) x f P (ones t + l))
  let b := freq s 16 a * 3 ^ ones t
  have hu : IsUnit b := (freq_unit s 16 ha).mul ((Kraw.three_unit _).pow _)
  have hden (l : ℕ) (_ : l ≤ M) :
      ‖G l‖ ^ 2 ≤ ∑ r ∈ S, c r * (z r ^ 2) ^ (ones t + l) := by
    unfold G
    by_cases hl : l ∈ T
    · rw [Set.indicator_of_mem hl, norm_scaled (show ones t + l < s from hl) _ _ _ hP]
      exact hreg _ hl
    rw [Set.indicator_of_notMem hl, norm_zero, zero_pow two_ne_zero]
    exact sum_nonneg fun r hr => mul_nonneg (hc r hr) (pow_nonneg (sq_nonneg _) _)
  have hcost : ‖Kraw.suffixSum M 15 b G‖ ≤ powerHead S c v z (ones t) :=
    Real.le_sqrt_of_sq_le (orbit_moment_bound h w hm hu hc hv _ hden)
  have hunit (l : ℕ) (_ : l ≤ M) : ‖G l‖ ≤ P * 1 ^ (ones t + l) := by
    rw [one_pow, mul_one]
    unfold G
    by_cases hl : l ∈ T
    · rw [Set.indicator_of_mem hl, norm_scaled (show ones t + l < s from hl) _ _ _ hP]
      exact mul_le_of_le_one_right hP (hf.price_le_one ..)
    rw [Set.indicator_of_notMem hl, norm_zero]
    exact hP
  have herr := (Kraw.fullSuffix_sub_le M 15 b (angle s u a) t G).trans
    (Kraw.suffixError_le (angle_le hb) zero_le_one t hunit)
  have hB : Kraw.B M 1 = 11 / 14 * M := by
    norm_num [Kraw.B, Kraw.p, Kraw.Z]
  rw [hB,one_pow,mul_one,ht'] at herr
  have hbnd : ‖Kraw.fullSuffix M 15 b (angle s u a) t G‖ ≤
      powerHead S c v z (ones t) + P * powerDrift k M (ones t) := by
    refine (norm_le_norm_sub_add _ (Swap.rotation (angle s u a) t *
      Kraw.suffixSum M 15 b G)).trans ?_
    rw [norm_mul, Swap.norm_rotation, one_mul, add_comm]
    exact add_le_add hcost herr
  let off (l : ℕ) := P * powerDrop s (ones t+l)
  have hbad (l : ℕ) (_ : l ≤ M) (hl : l ∉ T) :
      P * price s (k + M) (ones t+l) x f ≤ off l := by
    change ¬ ones t + l < s at hl
    rw [show off l = P * powerDrop s (ones t+l) by rfl, powerDrop, ite_eq_left (not_lt.mp hl)]
    exact mul_le_mul_of_nonneg_left (hf.price_le_one ..) hP
  rw [price, ite_eq_left hi', ← avg_mul]
  exact (retained_suffix (r := 15) hn hm hx hf hP ht' (T := T)
    (fun _ _ hl => hl) off (fun _ _ => mul_nonneg hP (powerDrop_nonneg _ _)) hbad).trans
      (add_le_add hbnd le_rfl)

theorem orbit_bound (h : OrbitBound 15 M E) (w : OrbitWeights 15 E W)
    (hm : 16 ≤ M) (hn : k + M = u + 16)
    (hx : x = 2 ^ u * (a : ResidueGroup s)) (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    (hf : Bounded f) (hP : 0 ≤ P)
    (hc : ∀ r ∈ S, 0 ≤ c r) (hv : ∀ r ∈ S, orbitMoment M W (z r) ≤ v r)
    (hv' : ∀ r ∈ S, 0 ≤ v r)
    (hreg : ∀ j, j < s → (P * price s (k + M) j x f) ^ 2 ≤
      ∑ r ∈ S, c r * (z r ^ 2) ^ j)
    {T : ℕ} (hT : T ≤ s) {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (hstop : ∀ i ≤ k, i < T → price s k i x f ≤ 1 / D) :
    P * ‖dft s x f‖ ≤ √(∑ r ∈ S, c r * v r * orbitTilt t (z r) ^ k) +
      P * avg k (fun i => min (1 / D) (powerDrift k M i)) +
      P * avg k (powerDrop T) + P * avg (k+M) (powerDrop s) := by
  have hbnd (i : ℕ) (hi : i ≤ k) :
      P * price s k i x f ≤ powerHead S c v z i + P * min (1 / D) (powerDrift k M i) +
        P * powerDrop T i + P * avg M (fun l => powerDrop s (i+l)) := by
    have hc₀ : 0 ≤ powerHead S c v z i := Real.sqrt_nonneg _
    have hd : 0 ≤ powerDrift k M i := by unfold powerDrift; positivity
    have hh := mul_nonneg hP (avg_nonneg (n := M) (g := fun l => powerDrop s (i+l))
      (fun l _ => powerDrop_nonneg _ _))
    rcases le_or_gt T i with hti | hti
    · rw [powerDrop, ite_eq_left hti,mul_one]
      have h₀ := mul_nonneg hP (le_min (by positivity : 0 ≤ 1/D) hd)
      linarith only [hh,hc₀,h₀,mul_le_of_le_one_right hP (hf.price_le_one s k i x)]
    rw [powerDrop, ite_eq_right hti.not_ge, mul_zero, add_zero]
    rcases le_total (1 / D) (powerDrift k M i) with h₁ | h₁
    · rw [min_eq_left h₁]
      linarith only [hh,hc₀,mul_le_mul_of_nonneg_left (hstop i hi hti) hP]
    rw [min_eq_right h₁]
    exact orbit_cut h w hm hn hx ha hb hf hP hc hv hreg hi (hti.trans_le hT)
  have hcost : avg k (powerHead S c v z) ≤ √(∑ r ∈ S, c r * v r * orbitTilt t (z r) ^ k) := by
    refine orbit_average (c := fun r => c r * v r) ht k (fun j _ => ?_)
    rw [powerHead, Real.sq_sqrt (sum_nonneg (fun r hr =>
      mul_nonneg (mul_nonneg (hc r hr) (hv' r hr)) (pow_nonneg (sq_nonneg _) _)))]
  have hn' : ‖dft s x f‖ ≤ avg k (fun i => price s k i x f) := norm_dft_le s k x hf
  refine (mul_le_mul_of_nonneg_left hn' hP).trans ?_
  rw [← avg_mul]
  refine (avg_mono hbnd).trans ?_
  rw [avg_add,avg_add,avg_add,avg_mul,avg_mul,avg_mul,avg_pair k M (powerDrop s)]
  exact add_le_add (add_le_add (add_le_add hcost le_rfl) le_rfl) le_rfl

end
end CollatzLocal.Narrow

namespace CollatzLocal.Narrow.Orbit
open Finset
def acc (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => acc f n + f n

theorem acc_eq (f : ℕ → ℕ) (n : ℕ) : acc f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc, sum_range_succ, ih]

def limit (i : ℕ) : ℕ := if i = 0 then 39 else if i = 1 then 970 else 5100

noncomputable def energy (i : ℕ) : ℝ := if i < 3 then (limit i : ℝ) / 1000 else ((15 : ℕ).choose i : ℝ) / 2
end CollatzLocal.Narrow.Orbit
end
