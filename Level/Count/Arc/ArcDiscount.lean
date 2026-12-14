module

public import Level.Count.Arc.ArcFinite
public import Level.Five.SwapError
public import Level.Five.SwapPrice
public import Level.Dyadic.Short

/-!
# A short-skip packet discount with no interval arithmetic

For delayed marks one common cut is needed on all branches. Append
a fixed suffix to a prefix. Use a single swap at the suffix when it
is cheaper than the full weighted binomial estimate at that count.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PacketDiscount
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open Five Five.Marked Five.Swap Binary

variable {s k m n u : ℕ} {x : ResidueGroup s} {a : ℤ}

def numerator (m k : ℕ) : ℕ :=
  row k fun i => min (2^k * L m * 81^m)
    ((2^k * A' m (m+4) + 3^i * B' m) * 80^m)

def denom (m k : ℕ) : ℕ := 160^k * L m * 80^m

def good (m n : ℕ) : Bool :=
  decide (0 < m ∧ m ≤ n ∧ 1000 * numerator m (n-m) ≤ 999 * denom m (n-m))

private theorem small : checkRange (good 2) 2 39 = true := by decide +kernel
private theorem short_check : checkRange (good 8) 41 45 = true := by decide +kernel
private theorem middle : checkRange (good 24) 86 35 = true := by decide +kernel
private theorem large : checkRange (good 40) 121 30 = true := by decide +kernel
private theorem last : checkRange (good 52) 151 10 = true := by decide +kernel

theorem choose_cut (hl : 2 ≤ n) (hu : n ≤ 160) : ∃ m, good m n = true := by
  rcases lt_or_ge n 41 with h₁ | h₁
  · exact ⟨2, checkRange_sound small hl h₁⟩
  rcases lt_or_ge n 86 with h₂ | h₂
  · exact ⟨8, checkRange_sound short_check h₁ h₂⟩
  rcases lt_or_ge n 121 with h₃ | h₃
  · exact ⟨24, checkRange_sound middle h₂ h₃⟩
  rcases lt_or_ge n 151 with h₄ | h₄
  · exact ⟨40, checkRange_sound large h₃ h₄⟩
  exact ⟨52, checkRange_sound last h₄ (by omega)⟩

noncomputable section

def surcharge (m k i : ℕ) : ℝ :=
  min ((81/80 : ℝ)^m) (A m (m+4) + B m * 3^i / 2^k)

def estimate (m k : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), p k i * t^i * surcharge m k i

private theorem surcharge_cast (hm : 0 < m) (k i : ℕ) :
    ((min (2^k * L m * 81^m)
      ((2^k * A' m (m+4) + 3^i * B' m) * 80^m) : ℕ) : ℝ) =
      (2^k * (L m : ℝ) * 80^m) * surcharge m k i := by
  rw [surcharge, Nat.cast_min, mul_min_of_nonneg _ _ (by positivity)]
  congr 1
  · push_cast
    rw [div_pow]
    field_simp
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, A'_cast hm, B'_cast hm]
  push_cast
  field_simp
  <;> ring

private theorem numerator_cast (hm : 0 < m) (k : ℕ) :
    (numerator m k : ℝ) = (denom m k : ℝ) * estimate m k := by
  rw [numerator, row_eq, estimate, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_mul, weight_cast (mem_range_succ_iff.mp hi), surcharge_cast hm, denom]
  push_cast
  rw [show (160 : ℝ) = 80 * 2 by norm_num, mul_pow]
  ring

theorem numerical (h : good m n = true) :
    0 < m ∧ m ≤ n ∧ estimate m (n-m) ≤ 0.999 := by
  rw [good, decide_eq_true_eq] at h
  obtain ⟨hm,hn,h⟩ := h
  have hu : 1000 * (numerator m (n-m) : ℝ) ≤ 999 * (denom m (n-m) : ℝ) :=
    by exact_mod_cast h
  have hd : 0 < (denom m (n-m) : ℝ) := by
    have ht := L_pos hm
    rw [denom]
    push_cast
    positivity
  refine ⟨hm,hn,le_of_mul_le_mul_left ?_ hd⟩
  rw [numerator_cast hm] at hu
  linarith only [hu]

def tariff (x : ResidueGroup s) (n : ℕ) : ℝ :=
  (∑ j ∈ range (n+1), ‖packet s n j x‖ * t^j) / 2^n

private theorem raw (x : ResidueGroup s) (n : ℕ) :
    tariff x n ≤ (81/80 : ℝ)^n := by
  have ht : 0 ≤ t := by norm_num [t]
  rw [tariff, show (81/80 : ℝ) = (t+1)/2 by norm_num [t], div_pow, add_pow]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (by positivity)
  rw [one_pow, mul_one, mul_comm (t ^ j)]
  exact mul_le_mul_of_nonneg_right (norm_packet_le ..) (pow_nonneg ht _)

private theorem appended {s k m : ℕ} (hm : 0 < m) {x : ResidueGroup s}
    (hx : x = 2^(k+m-1) * (a : ResidueGroup s)) (ha : Odd a)
    (hb : 2^(k+m) * |a| ≤ (3 : ℤ)^s) (i : ℕ) :
    tariff (3^i * (x * 2⁻¹^k)) m ≤ surcharge m k i := by
  refine le_min (raw _ _) ?_
  have ht : 0 < t := by norm_num [t]
  apply le_of_mul_le_mul_left _ (pow_pos ht i)
  refine le_trans ?_ (Swap.packet_le hm hx ha hb i (m+4))
  rw [tariff, ← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j hj => ?_) (by positivity)
  have hj' := mem_range_succ_iff.mp hj
  rw [ite_eq_left (by omega : 4 ≤ m+4-j), pow_add]
  exact le_of_eq (by ring)

private theorem append_phase (x : ResidueGroup s) (v w : BWord) (hw : w.length = m) :
    fxChar s (-(x * (num (v ++ w) : ResidueGroup s) * 2⁻¹^(k+m))) =
      fxChar s (-(x * (num v : ResidueGroup s) * 2⁻¹^k)) *
      fxChar s (-(3^ones v * (x * 2⁻¹^k) * (num w : ResidueGroup s) * 2⁻¹^m)) := by
  rw [Kraw.num_append, hw, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, pow_add, ← AddChar.map_add_eq_mul]
  congr 1
  linear_combination -(x * num v * 2⁻¹^k) * two_pow_mul_inv_two_pow s m

theorem split_packet (x : ResidueGroup s) (k m r : ℕ) :
    packet s (k+m) r x =
      ∑ i ∈ range (k+1), packet s k i x *
        ∑ j ∈ range (m+1), if i+j = r then
          packet s m j (3^i * (x * 2⁻¹^k)) else 0 := by
  rw [packet, part, sum_filter, Kraw.sum_words_append,
    ← sum_fiberwise_of_maps_to (s := allWords k) (g := ones) (t := range (k+1))
      (fun _ hw => Kraw.ones_mem hw)]
  refine sum_congr rfl fun i _ => ?_
  rw [packet, sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [← sum_fiberwise_of_maps_to (s := allWords m) (g := ones) (t := range (m+1))
    (fun _ hw => Kraw.ones_mem hw), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hi := (mem_filter.mp hv).2
  split
  next he =>
    rw [packet, mul_sum]
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨hw,hj⟩ := mem_filter.mp hw
    rw [ones_append, hi, hj, ite_eq_left he, append_phase x v w (mem_allWords.mp hw), hi]
  next he =>
    rw [mul_zero]
    refine sum_eq_zero fun w hw => ?_
    rw [ones_append, hi, (mem_filter.mp hw).2, ite_eq_right he]

def continuationMass (x : ResidueGroup s) (k m i j : ℕ) : ℝ :=
  (k.choose i : ℝ) * ‖packet s m j (3^i * (x * 2⁻¹^k))‖ * t^(i+j)

theorem split_bound (x : ResidueGroup s) (k m r : ℕ) :
    ‖packet s (k+m) r x‖ * t^r ≤
      ∑ i ∈ range (k+1), ∑ j ∈ range (m+1),
        if i+j = r then continuationMass x k m i j else 0 := by
  have ht : 0 < t := by norm_num [t]
  rw [split_packet]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_pos ht r).le).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (norm_packet_le ..) (norm_sum_le _ _) (norm_nonneg _) (by positivity))
    (pow_pos ht r).le) ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  split
  next he => rw [continuationMass, he]
  next => simp

theorem tariff_split (x : ResidueGroup s) (k m : ℕ) :
    tariff x (k+m) ≤ ∑ i ∈ range (k+1), p k i * t^i *
      tariff (3^i * (x * 2⁻¹^k)) m := by
  rw [tariff]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun r _ => split_bound x k m r)
    (by positivity)).trans_eq ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, tariff, ← mul_div_assoc, mul_sum, sum_div, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hm : i+j ∈ range (k+m+1) :=
    mem_range_succ_iff.mpr (Nat.add_le_add (mem_range_succ_iff.mp hi) (mem_range_succ_iff.mp hj))
  rw [sum_ite_eq, ite_eq_left hm, continuationMass, p, pow_add, pow_add]
  ring

theorem tariff_swap (hm : 0 < m) (hx : x = 2^(k+m-1) * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2^(k+m) * |a| ≤ (3 : ℤ)^s) :
    tariff x (k+m) ≤ estimate m k := by
  have ht : 0 < t := by norm_num [t]
  refine (tariff_split x k m).trans (sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (appended hm hx ha hb i) (by unfold p; positivity)

theorem tariff_odd (ha : Odd a) (hb : 2 * |a| ≤ (3 : ℤ)^s) :
    tariff (a : ResidueGroup s) 2 ≤ 0.999 := by
  have h₀ : ‖packet s 2 0 (a : ResidueGroup s)‖ = 1 := by
    rw [packet, show part 2 0 = {[false, false]} by decide, sum_singleton, AddChar.norm_apply]
  have h₂ : ‖packet s 2 2 (a : ResidueGroup s)‖ = 1 := by
    rw [packet, show part 2 2 = {[true, true]} by decide, sum_singleton, AddChar.norm_apply]
  have hq := short_phase s (-a) ha.neg (by rwa [abs_neg])
  rw [Int.cast_neg, neg_mul] at hq
  have he := short_total s (a : ResidueGroup s)
  rw [totalWeight, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
    h₀, h₂] at he
  rw [tariff, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, h₀, h₂, t]
  linarith only [he,hq]

theorem tariff_cut (ha : Odd a) (hb : 2^(u+1) * |a| ≤ (3 : ℤ)^s) (hu : u < 160) :
    tariff (2^u * (a : ResidueGroup s)) (max 2 (u+1)) ≤ 0.999 := by
  rcases Nat.eq_zero_or_pos u with rfl | h
  · rw [pow_zero, one_mul, max_eq_left (by decide : 0+1 ≤ 2)]
    exact tariff_odd ha (by simpa only [zero_add, pow_one] using hb)
  rw [max_eq_right (by omega : 2 ≤ u+1)]
  obtain ⟨m,ht⟩ := choose_cut (n := u+1) (by omega) (by omega)
  obtain ⟨hm,hle,hest⟩ := numerical ht
  have he := Nat.sub_add_cancel hle
  have hcost := tariff_swap (s := s) (x := 2^u * (a : ResidueGroup s))
    (k := u+1-m) hm (by rw [he, Nat.add_sub_cancel]) ha (by rwa [he])
  rw [he] at hcost
  exact hcost.trans hest

end

private theorem growth_check : ∀ s < 526, 77 ≤ s → ArcInteger.PacketPrice s 1 40 41 := by
  decide +kernel

theorem growth {s j : ℕ} (hs : s ≤ 525) (hj : j+76 ≤ s) :
    delayWeight s ≤ t^j * delayWeight (s-j) := by
  have ht : 0 < t := by norm_num [t]
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    have he := (growth_check s (by omega) (by omega)).bound (by decide)
    rw [ite_eq_left (by omega : 1 < s), div_le_iff₀ (delayWeight_pos _)] at he
    have hu : delayWeight s ≤ t * delayWeight (s-1) := by simpa [t] using he
    rw [pow_succ', mul_assoc, show s-(j+1) = s-1-j by omega]
    exact hu.trans (mul_le_mul_of_nonneg_left (ih (by omega) (by omega)) ht.le)

theorem short_row (hs : s ≤ 525) (hu : u < 160) (hd : max 2 (u+1) + 76 ≤ s)
    (ha : Odd a) (hb : 2^(u+1) * |a| ≤ (3 : ℤ)^s) :
    ∃ n ≤ delayCut s, ∑ j ∈ range (n+1),
      delayCharge (2^u * (a : ResidueGroup s)) n j ≤ 0.999 := by
  refine ⟨max 2 (u+1), by unfold delayCut; omega, ?_⟩
  refine le_trans ?_ (tariff_cut ha hb hu)
  rw [tariff, sum_div]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range_succ_iff.mp hj
  have hratio : delayWeight s / delayWeight (s-j) ≤ t^j :=
    (div_le_iff₀ (delayWeight_pos _)).mpr (growth hs (by omega))
  rw [ArcInteger.delayCharge_eq, ite_eq_left (by omega : j < s),
    entry, norm_div, norm_pow, Complex.norm_ofNat, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (norm_nonneg _))
    (by positivity)

open ArcInteger in
/-- The remaining delayed receipts, after an analytic two-cut discount. -/
def Difficult (cap : ℕ) : Prop :=
  ∀ s, 41 ≤ s → s ≤ cap → ∀ u, 2^(u+1) ≤ 3^s →
    (160 ≤ u ∨ s < max 2 (u+1) + 76) → ∃ G : ℕ, 0 < G ∧
    ∀ i < G, 2^u * (2*G) ≤ (i+1)*3^s → ∀ b < 2^17, Odd b →
      ∃ l r d, Window i (2*G) l r d ∧
      ∃ (c : Receipt) (B : ℕ → ℕ → ℕ), c.acceptPacket B s u b l r d = true

open ArcInteger in
theorem Difficult.rows {cap : ℕ} (hc : cap ≤ 525) (h : Difficult cap) : DelayRows cap := by
  intro s hs hcap x hx
  obtain ⟨u,a,ho,he,_,_,rfl⟩ := Binary.center (by omega) x hx
  have hp : 0 < |a| := abs_pos.mpr (by rintro rfl; simp at ho)
  have hu : (2 : ℕ)^(u+1) ≤ 3^s := by
    have hh := (le_mul_of_one_le_right (by positivity : (0 : ℤ) ≤ 2^(u+1))
      (by omega : 1 ≤ |a|)).trans he
    exact_mod_cast hh
  by_cases hbad : 160 ≤ u ∨ s < max 2 (u+1)+76
  case neg => exact short_row (hcap.trans hc) (by omega) (by omega) ho he
  obtain ⟨G,hG,hcells⟩ := h s hs hcap u hu hbad
  obtain ⟨i,hig,hdepth,hl,hr⟩ := real_cell hG hp he
  have hao : Odd |a| := by
    rcases le_total 0 a with ha | ha
    · rwa [abs_of_nonneg ha]
    rw [abs_of_nonpos ha]
    exact ho.neg
  obtain ⟨b,hb,hbo,hdiv⟩ := odd_lift s hao
  obtain ⟨l,r,d,hwin,c,B,hc⟩ := hcells i hig hdepth b hb hbo
  have hbounds := hwin.bounds (by positivity)
  have hi : |(2 : ℝ)^u * (|a| : ℤ) / 3^s - (l : ℝ)/d| ≤ (r : ℝ)/d :=
    abs_le.mpr ⟨by linarith only [hl,hbounds.1], by linarith only [hr,hbounds.2]⟩
  obtain ⟨hn,hcost⟩ := Receipt.packet hc hdiv hi
  refine ⟨c.n, hn, ?_⟩
  rcases le_total 0 a with ha | ha
  · rwa [abs_of_nonneg ha] at hcost
  simpa only [abs_of_nonpos ha, Int.cast_neg, mul_neg, delayCharge_neg] using hcost

end CollatzLocal.Narrow.PacketDiscount
end
