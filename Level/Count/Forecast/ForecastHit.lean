module

public import Level.Count.Comparison.ErrorPack
public import Level.Count.Comparison.ErrorExcess
public import Level.Count.Base.GateBatchRead

/-!
# Renewal charges from the first-hit digits

Express the decreasing variation estimate as a sum of 117 positive
steps. Each step costs one tail of the first-hit array. The common
radix lets us recover that tail by a shift and a single remainder.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ForecastRenew

open Finset Batch CollatzPosDens.Level.FixedTime Five

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => total f i + f i

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ]

-- Each entry stores the threshold in sixteen bits and the decrement above it.
set_option linter.style.longLine false in
def record (i : ℕ) := (0x263F23E0044500003B622914042F00007ECEAF9904190000458660B6040300004A73666503EE00006028671E03D90000A806FDDC03C500007B91BBCF03B100008D03C242039E0000AA653C4B038B0000E6A0B49603780000D770565303660000E48CFD1C035400010CB71A840342000153CF8D63033100013BDCDE2903200001544F7E9E031000019EA4AC7803000001A6A98DCD02F00001C147692E02E10002138A8C0202D200028D7380DB02C300029DAE375E02B40002F9745F4002A6000383508E3E0298000395421009028A00044122F04D027D0004F130CC4102700005A6854602026300064012A03D02560007554CBD63024A000852DC94E4023E00098CF351640232000A0E75AFB70226000B468DC2F7021B000D73683A6D0210000F001266E30205000F571FA22F01FA0011D102BECA01F000146D37935C01E6001784D54F2B01DC001A8F2942E401D2001B6CEF1C3901C8001EBAA3103501BF002279F94A4F01B60028188D311B01AD002C2F57DFF201A4002BB9D789F2019B0030EFDDB8860193003588D77AD2018B003C88F29E51018300439FB4347D017B0048C1A100B701730048A879B331016B004F4D1887D001640057B7941044015D0060775E13040156006D74F4C3BC014F0077BA6BEE260148008265633CC70141007ADF5E7EE5013A0081EF2DFBBD013400904A4D656E012E00984D0C3510012800A8E6BE12F3012200B3FA13649F011C00C52C691FC6011600D680252380011000C7773C563E010A00D69F051D78010500E53AFF7397010000EF16115F5400FB0105E55F404F00F60117C072A8E900F10117478AA1A700EC01349DE60F0E00E7014995E6CF1500E201581123C4F900DD01585EB4058900D8014D62ACD22D00D4016CF2D62BEE00D001860F0C9FEE00CC019B8D4DCA0B00C801A56CD6E6B700C401B97ECEE2F800C002005F3A534B00BC01F8420746BA00B80214AEB8A06600B402665C78DED500B00279386F40D200AC0237954F571500A8023FD42A6D8300A50268A06F47AB00A2025E5E360F42009F0297F6476BB0009C02BD5D1B9AEE009902E5A496625900960314E6665FCE0093031C18563AD1009003663D92BADA008D03AB719E7158008A03E8B4B7913C0087041987FD54800084046995A28094008104EE33D22E06007E05438785ECFD007B04F6EF152BE4007803E2815A3C3A0076055BB295552000740551E612F8930072060C7FD468DC0070064F3BB4368D006E082D7712F0A5006C0660A85598BC006A0AC1D568FBA10068045CB4C8CA63006662439A352F250064 >>> (64 * i)) % base

def node (i : ℕ) := max 1 (record i % 65536)
def decrement (i : ℕ) := record i / 65536
def bottom : ℕ := 43356614239
def level (s i : ℕ) := if s < node i then decrement i else 0
def val (s : ℕ) := bottom + total (level s) 117
noncomputable def V (s : ℕ) : ℝ := (val s : ℝ) / 2 ^ 48

theorem V_nonneg (s : ℕ) : 0 ≤ V s := by unfold V; positivity

theorem V_zero : 1 ≤ V 0 := by
  have h : val 0 = 2 ^ 48 := by decide +kernel
  norm_num [V, h]

theorem V_step {s : ℕ} (hs : 0 < s) (h : ∀ i < 117, node i ≠ s) :
    V (s - 1) ≤ V s := by
  have hv : val (s - 1) = val s := by
    rw [val, val, total_eq, total_eq]
    refine congrArg (bottom + ·) (sum_congr rfl fun i hi => ?_)
    have := h i (mem_range.mp hi)
    unfold level
    split_ifs <;> omega
  rw [V, V, hv]

/-- The last two conditions bound the sum of all digits by the flattening modulus. -/
def Clean (X N : ℕ) : Prop :=
  X < bound N ∧ X % base = 0 ∧ X &&& ((2 ^ 48 - 1) * repeatOnes N) = X ∧
  N * (2 ^ 48 - 1) < base - 1

instance (X N : ℕ) : Decidable (Clean X N) := by unfold Clean; infer_instance

def tail (X k : ℕ) := (X - X % bound k) % (base - 1)

variable {X N : ℕ}

private theorem bounded (h : Clean X N) {i : ℕ} (hi : i < N) : digit X i ≤ 2 ^ 48 - 1 := by
  have hm := congrArg (fun x => digit x i) h.2.2.1
  rw [copies, digit_mask, digit_vec (const_fits (by decide : 2 ^ 48 - 1 < base)) hi] at hm
  exact hm.symm.trans_le Nat.and_le_right

theorem tail_eq (h : Clean X N) (k : ℕ) :
    tail X k = ∑ i ∈ range N, if k ≤ i then digit X i else 0 := by
  let f := fun i => if k ≤ i then digit X i else 0
  have hx : X < base ^ N := by rw [← bound_pow]; exact h.1
  have he : X - X % bound k = vec N f := by
    calc
      _ = vec N (digit X) - vec N (digit X) % bound k := by rw [vec_digit hx]
      _ = _ := by
        have hd : ∀ i < N, (if i < k then digit X i else 0) ≤ digit X i := by
          intro i hi
          split <;> omega
        rw [Pack.trim_vec (digit_lt X N), vec_diff (f := digit X)
          (g := fun i => if i < k then digit X i else 0) hd]
        refine vec_congr fun i _ => ?_
        unfold f
        split_ifs <;> omega
  have hf : ∑ i ∈ range N, f i < base - 1 := by
    refine lt_of_le_of_lt ?_ h.2.2.2
    calc
      _ ≤ ∑ _i ∈ range N, (2 ^ 48 - 1 : ℕ) := by
        refine sum_le_sum fun i hi => ?_
        unfold f
        split
        · exact bounded h (mem_range.mp hi)
        · exact Nat.zero_le _
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  rw [tail, he]
  exact (show _ = _ from flatten N f).trans (Nat.mod_eq_of_lt hf)

private theorem total_hits (h : Clean X N) :
    ∑ d ∈ range N, digit X d = tail X 0 := by
  simp only [tail_eq h, Nat.zero_le, ite_true]

def weight (X m : ℕ) : ℕ :=
  tail X 0 * bottom + total (fun i => tail X (m + 1 - node i) * decrement i) 117

theorem weight_eq (h : Clean X N) (m : ℕ) :
    ∑ d ∈ range N, digit X d * val (m - d) = weight X m := by
  simp only [val, weight, total_eq, mul_add, mul_sum, sum_add_distrib]
  rw [← sum_mul, total_hits h, sum_comm]
  refine congrArg (tail X 0 * bottom + ·) (sum_congr rfl fun i _ => ?_)
  rw [tail_eq h, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  have hi : 1 ≤ node i := le_max_left _ _
  unfold level
  split_ifs <;> omega

/-- A zero digit at count zero removes the exceptional value of the test there. -/
theorem weighted_le (h : Clean X N) (m k : ℕ) (a : ℕ → ℝ)
    (ha : ∀ d, d ≠ 0 → a d ≤ k * V (m - d)) :
    (∑ d ∈ range N, (digit X d : ℝ) / 2 ^ 48 * a d) ≤
      ((k * weight X m : ℕ) : ℝ) / 2 ^ 96 := by
  have h₀ : digit X 0 = 0 := by rw [digit, pow_zero, Nat.div_one, h.2.1]
  rw [← weight_eq h, mul_sum, Nat.cast_sum, sum_div]
  refine sum_le_sum fun d _ => ?_
  by_cases hd : d = 0
  · simp [hd, h₀]
  refine (mul_le_mul_of_nonneg_left (ha d hd) (by positivity)).trans_eq ?_
  rw [V]
  push_cast
  ring

/-- Exact prefix of a binomial row, obtained by the Pascal ratio. -/
def counts (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t + 1, i, c => c + counts n t (i + 1) (c * (n - i) / (i + 1))

private theorem counts_eq (n k : ℕ) : counts n k 0 1 = ∑ i ∈ range k, n.choose i := by
  have aux (r i : ℕ) :
      (∑ j ∈ range i, n.choose j) + counts n r i (n.choose i) =
        ∑ j ∈ range (i + r), n.choose j := by
    induction r generalizing i with
    | zero => simp [counts]
    | succ r ih =>
      rw [counts, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i),
        ← add_assoc, ← sum_range_succ, show i + r.succ = i + 1 + r by omega]
      exact ih (i + 1)
  simpa using aux k 0

theorem late_eq {n k : ℕ} (hk : k ≤ n + 1) :
    lateFee k n = (counts n k 0 1 : ℝ) / 2 ^ n := by
  rw [lateFee, bmass, sum_filter, counts_eq, Nat.cast_sum, sum_div]
  calc
    _ = ∑ w ∈ allWords n, if ones w < k then ((2 : ℝ)^n)⁻¹ else 0 := by
      exact sum_congr rfl fun w hw => by rw [mem_allWords.mp hw]
    _ = _ := by
      rw [Kraw.sum_words_count n (fun i => if i < k then ((2 : ℝ)^n)⁻¹ else 0)]
      have he : ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
          (if i < k then ((2 : ℝ)^n)⁻¹ else 0) =
          ∑ i ∈ range k, (n.choose i : ℝ) * (if i < k then ((2 : ℝ)^n)⁻¹ else 0) := by
        refine (sum_subset (range_mono hk) (fun i _ hi => ?_)).symm
        rw [ite_eq_right (mt mem_range.mpr hi), mul_zero]
      rw [he]
      refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left (mem_range.mp hi), div_eq_mul_inv]

def reveal (n k : ℕ) := (counts n k 0 1 * 2 ^ 48 + 2 ^ n - 1) / 2 ^ n

theorem reveal_le {n k : ℕ} (hk : k ≤ n + 1) :
    lateFee k n ≤ (reveal n k : ℝ) / 2 ^ 48 := by
  rw [late_eq hk, div_le_div_iff₀ (by positivity) (by positivity)]
  have he : counts n k 0 1 * 2 ^ 48 ≤ reveal n k * 2 ^ n := by
    have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
    let x := counts n k 0 1 * 2 ^ 48 + 2 ^ n - 1
    have hd := Nat.mod_add_div x (2 ^ n)
    have hu := Nat.mod_lt x hp
    rw [mul_comm (reveal n k)]
    change counts n k 0 1 * 2 ^ 48 ≤ 2 ^ n * (x / 2 ^ n)
    unfold x at *
    omega
  exact_mod_cast he

end CollatzLocal.Narrow.ForecastRenew
end
