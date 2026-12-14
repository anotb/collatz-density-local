module

public import Level.Count.Forecast.BudgetProject
public import Level.Count.Header.HeaderBase

/-!
# Binary growth with adaptive row endings

The next odd coefficient may depend on the lower decisions. In addition,
finishing one row can add a constant to the remaining numerator. Both
operations preserve the same integer recursion on the two cardinalities.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset FourRoute.Harper

/-- A tree of attainable integer offsets. Only the parity of the new
mark is prescribed. At zero marks or zero width, one offset suffices. -/
inductive Rich : ℕ → ℕ → (ℤ → Prop) → Prop
  | done {m r : ℕ} {S : ℤ → Prop} (stop : m = 0 ∨ r = 0) (any : ∃ w, S w) :
      Rich m r S
  | shift {m r : ℕ} {S F : ℤ → Prop} (a : ℤ) (hf : Rich m r F)
      (h : ∀ w, F w → S (a + w)) : Rich m r S
  | step {m r : ℕ} {S F P : ℤ → Prop} {c : ℤ} (hc : Odd c)
      (hf : Rich m (r + 1) F) (hp : Rich m r P)
      (free : ∀ w, F w → S (2 * w)) (paid : ∀ w, P w → S (c + 2 * w)) :
      Rich (m + 1) (r + 1) S

namespace Rich

private theorem lift_move {m x y i j : ℕ} {b e r d w : ℤ}
    (hd : b * ((j : ℤ) - i) + e = r + 2 * d)
    (hw : w ≡ b * ((y : ℤ) - x) + d [ZMOD (2 : ℤ) ^ m]) :
    r + 2 * w ≡ b * (((2 * y + j : ℕ) : ℤ) - ((2 * x + i : ℕ) : ℤ)) + e
      [ZMOD (2 : ℤ) ^ (m + 1)] := by
  rw [pow_succ', show b * (((2 * y + j : ℕ) : ℤ) - ((2 * x + i : ℕ) : ℤ)) + e =
    r + 2 * (b * ((y : ℤ) - x) + d) by push_cast; linear_combination hd]
  exact (hw.mul_left' (c := 2)).add_left r

private theorem binary_sum (k : ℕ) (F : ℕ → ℕ) :
    (∑ y ∈ range (k * 2), F y) =
      (∑ y ∈ range k, F (2 * y + 0)) + ∑ y ∈ range k, F (2 * y + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * 2 = k * 2 + 1 + 1 by omega,
      sum_range_succ F, sum_range_succ F, ih, sum_range_succ _ k, sum_range_succ _ k,
      Nat.mul_comm k 2]
    simp only [Nat.add_zero]
    ring

private def branch (m : ℕ) (X : Finset ℕ) (i : ℕ) : Finset ℕ :=
  (range (2 ^ m)).filter fun x => 2 * x + i ∈ X

private theorem branch_card {m : ℕ} {X : Finset ℕ} (hX : X ⊆ range (2 ^ (m + 1))) :
    X.card = (branch m X 0).card + (branch m X 1).card := by
  have h := binary_sum (2 ^ m) (fun i => if i ∈ X then 1 else (0 : ℕ))
  have hf : (range (2 ^ (m + 1))).filter (fun i => i ∈ X) = X := by
    ext i
    rw [mem_filter]
    exact ⟨And.right, fun hi => ⟨hX hi, hi⟩⟩
  rw [← pow_succ] at h
  simpa only [sum_boole, hf, Nat.cast_id, branch] using h

private theorem bit_lt {m y j : ℕ} (hy : y < 2 ^ m) (hj : j < 2) :
    2 * y + j < 2 ^ (m + 1) := by
  rw [pow_succ]
  omega

private theorem merge {m r a b u v : ℕ} (ha : a ≤ 2 ^ m) (hb : b ≤ 2 ^ m)
    (hu : BinaryCover m (r + 1) a u) (hv : BinaryCover m (r + 1) b v)
    (hu' : BinaryCover m r b u) (hv' : BinaryCover m r a v) :
    BinaryCover (m + 1) (r + 1) (a + b) (u + v) := by
  rcases le_total b a with h | h
  · exact .split ha h hu hv hv'
  · rw [add_comm a, add_comm u]
    exact .split hb h hv hu hu'

private theorem parity_pair (m r : ℕ) (a u : ℕ → ℕ) (ha : ∀ i, a i ≤ 2 ^ m)
    {b c : ℤ} (hb : Odd b) (hc : Odd c) (e : ℤ)
    (hf : ∀ i j : ℕ, j < 2 → (b * ((j : ℤ) - i) + e) % 2 = 0 →
      BinaryCover m (r + 1) (a i) (u j))
    (hg : ∀ i j : ℕ, j < 2 → (b * ((j : ℤ) - i) + e - c) % 2 = 0 →
      BinaryCover m r (a i) (u j)) :
    BinaryCover (m + 1) (r + 1) (a 0 + a 1) (u 0 + u 1) := by
  obtain ⟨l, hl⟩ := hb
  obtain ⟨q, hq⟩ := hc
  by_cases he : e % 2 = 0
  · refine merge (ha 0) (ha 1) (hf 0 0 (by decide) ?_) (hf 1 1 (by decide) ?_)
      (hg 1 0 (by decide) ?_) (hg 0 1 (by decide) ?_) <;> norm_num <;> omega
  · rw [add_comm (u 0)]
    refine merge (ha 0) (ha 1) (hf 0 1 (by decide) ?_) (hf 1 0 (by decide) ?_)
      (hg 1 1 (by decide) ?_) (hg 0 0 (by decide) ?_) <;> norm_num <;> omega

variable {m r : ℕ} {S : ℤ → Prop} {b : ℤ}

private theorem count (h : Rich m r S) (hb : Odd b) {e : ℤ} {X Y : Finset ℕ}
    (hx : X ⊆ range (2 ^ m)) (hy : Y ⊆ range (2 ^ m))
    (hit : ∀ x ∈ X, ∀ y : ℕ, y < 2 ^ m → ∀ w, S w →
      w ≡ b * ((y : ℤ) - x) + e [ZMOD (2 : ℤ) ^ m] → y ∈ Y) :
    BinaryCover m r X.card Y.card := by
  induction h generalizing X Y e with
  | @done m r S stop any =>
    obtain ⟨z, hz⟩ := any
    have hX := (card_le_card hx).trans_eq (card_range _)
    have hcov : Covers m 0 b (e - z) (fun _ => 1) X Y := by
      intro x hxx y hyy j hj w hw hm
      have hj' : j = 0 := by omega
      subst j
      obtain ⟨_, _, _, rfl⟩ := hw
      simp only [range_zero, sum_empty] at hm
      apply hit x hxx y hyy z hz
      simpa only [zero_add, ← add_sub_assoc, sub_add_cancel] using hm.add_right z
    have hle := covers_curve (c := fun _ => 1) hb (fun _ => by decide) hx hy hcov
    rw [curve_no_marks hX] at hle
    have he' := Nat.cast_le.mp hle
    rcases stop with rfl | rfl
    · exact .leaf hX he'
    · exact .exhausted hX he'
  | @shift m r S F a _ hs ih =>
    apply ih (e := e - a) hx hy
    intro x hxx y hyy w hw hm
    apply hit x hxx y hyy _ (hs w hw)
    rw [show b * ((y : ℤ) - x) + e = a + (b * ((y : ℤ) - x) + (e - a)) by ring]
    exact hm.add_left a
  | @step m r S F P c hc _ _ hf hp ihf ihp =>
    rw [branch_card hx, branch_card hy]
    refine parity_pair m r (fun i => (branch m X i).card) (fun j => (branch m Y j).card)
      (fun i => (card_le_card (filter_subset _ _)).trans_eq (card_range _)) hb hc e ?_ ?_
    · intro i j hj he
      let d := (b * ((j : ℤ) - i) + e) / 2
      have hd : b * ((j : ℤ) - i) + e = 0 + 2 * d := by unfold d; omega
      apply ihf (e := d) (filter_subset _ _) (filter_subset _ _)
      intro x hxx y hyy w hw hm
      have hh := lift_move hd hm
      rw [zero_add] at hh
      exact mem_filter.mpr ⟨mem_range.mpr hyy, hit _ (mem_filter.mp hxx).2 _
        (bit_lt hyy hj) _ (hf w hw) hh⟩
    · intro i j hj he
      let d := (b * ((j : ℤ) - i) + e - c) / 2
      have hd : b * ((j : ℤ) - i) + e = c + 2 * d := by unfold d; omega
      apply ihp (e := d) (filter_subset _ _) (filter_subset _ _)
      intro x hxx y hyy w hw hm
      exact mem_filter.mpr ⟨mem_range.mpr hyy, hit _ (mem_filter.mp hxx).2 _
        (bit_lt hyy hj) _ (hp w hw) (lift_move hd hm)⟩

def Relation (m : ℕ) (S : ℤ → Prop) (b : ℤ) (x y : Fin (2 ^ m)) : Prop :=
  ∃ w, S w ∧ w ≡ b * ((y.val : ℤ) - x.val) [ZMOD (2 : ℤ) ^ m]

theorem cover (h : Rich m r S) (hb : Odd b)
    (A B : Finset (Fin (2 ^ m))) (hAB : ∀ i ∈ A, ∀ j, Relation m S b i j → j ∈ B) :
    BinaryCover m r A.card B.card := by
  have hf : Function.Injective (Fin.val : Fin (2 ^ m) → ℕ) := fun _ _ e => Fin.ext e
  have hr (X : Finset (Fin (2 ^ m))) : X.image Fin.val ⊆ range (2 ^ m) := by
    intro y hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    exact mem_range.mpr u.isLt
  rw [← card_image_of_injective A hf, ← card_image_of_injective B hf]
  apply h.count hb (e := 0) (hr A) (hr B)
  intro x hx y hy w hw he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  rw [add_zero] at he
  exact mem_image.mpr ⟨⟨y, hy⟩, hAB i hi _ ⟨w, hw, he⟩, rfl⟩

private theorem mono_card {x y : ℕ} (h : BinaryCover m r x y) : x ≤ y := by
  induction h with
  | exhausted _ he | leaf _ he => exact he
  | split _ _ _ _ _ a c _ => exact Nat.add_le_add a c

theorem neighbor (h : Rich m r S) (hb : Odd b) (x : Fin (2 ^ m)) :
    ∃ y, Relation m S b x y := by
  by_contra! hn
  have hc := h.cover hb {x} ∅ (by
    intro i hi y hy
    obtain rfl := mem_singleton.mp hi
    exact (hn y hy).elim)
  simpa using mono_card hc

end Rich

end CollatzLocal.Narrow

/-!
# Accounting for the seven adaptive rows

At most two rows can finish with five marks. A charge above 117,000
units is possible only at one of two precise ending times. Reserving
both charges leaves an interval shorter than the carry dictionary.
-/

namespace CollatzLocal.Narrow.Adaptive

open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

def scale : ℕ := 3 ^ 14 * 2 ^ 155

def cap (t : ℕ) : ℕ :=
  if t < 100 then 8 else if t < 131 then 7 else if t < 149 then 6 else 5

def allowed (t k : ℕ) : Prop :=
  k ≤ 8 ∧ (k = 8 → t ≤ 100) ∧ (k = 7 → t ≤ 131) ∧ (k = 6 → t ≤ 149)

def penalty (t : ℕ) : ℕ := if t < 149 then 0 else if t < 154 then 1 else 2

def reserve (t : ℕ) : ℕ := if t < 131 then 0 else if t < 149 then 34000 else 150000

def charge (t k : ℕ) : ℕ :=
  if t = 131 ∧ k = 7 then 151000 else if t = 149 ∧ k = 6 then 233000 else 117000

/-- Header bound as a function of marks placed below it. -/
def budget (k : ℕ) : ℕ :=
  if k = 8 then (3 ^ 5 - 2 ^ 5) * 2 ^ 86
  else if k = 7 then (3 ^ 6 - 2 ^ 6) * 2 ^ 54
  else if k = 6 then 71000000000000
  else 551000000000

theorem allowed_zero (t : ℕ) : allowed t 0 := by simp [allowed]

theorem allowed_next {t k : ℕ} (h : k < cap t) : allowed (t + 1) k ∧ allowed (t + 1) (k + 1) := by
  unfold cap at h
  unfold allowed
  split_ifs at h <;> omega

theorem penalty_two (t : ℕ) : penalty t ≤ 2 := by unfold penalty; split_ifs <;> decide

theorem enough {s t k : ℕ} (ht : t ≤ 155) (hk : s + k ≤ t) (h : cap t ≤ k) :
    6 + penalty s ≤ k + penalty t := by
  unfold cap at h
  unfold penalty
  split_ifs at * <;> omega

theorem charge_bound {s t k : ℕ} (hk : s + k ≤ t) :
    reserve s + charge t k ≤ 117000 + reserve t := by
  unfold reserve charge
  split_ifs <;> omega

theorem reserve_max (t : ℕ) : reserve t ≤ 150000 := by unfold reserve; split_ifs <;> decide

private theorem by_time {M t u N : ℕ} (ht : t ≤ u) (h : 2 ^ u * M ≤ N) :
    2 ^ t * M ≤ N := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)).trans h

theorem size_bound {t k : ℕ} (ht : t ≤ 155) (ha : allowed t k) :
    2 ^ t * (budget k + 3 ^ 14) ≤ charge t k * scale := by
  obtain ⟨_, h8, h7, h6⟩ := ha
  by_cases h : k = 8
  · subst k
    simp only [charge, show (8 : ℕ) ≠ 7 by decide, show (8 : ℕ) ≠ 6 by decide,
      and_false, ite_false]
    exact by_time (h8 rfl) (by decide +kernel)
  by_cases h' : k = 7
  · subst k
    rcases (h7 rfl).eq_or_lt with rfl | hu
    · decide +kernel
    rw [show charge t 7 = 117000 by unfold charge; split_ifs <;> omega]
    exact by_time (show t ≤ 130 by omega) (by decide +kernel)
  by_cases h'' : k = 6
  · subst k
    rcases (h6 rfl).eq_or_lt with rfl | hu
    · decide +kernel
    rw [show charge t 6 = 117000 by unfold charge; split_ifs <;> omega]
    exact by_time (show t ≤ 148 by omega) (by decide +kernel)
  simp only [budget, charge, h, h', h'', and_false, ite_false]
  exact by_time ht (by decide +kernel)

/-- A completed physical row, before division by the ternary modulus. -/
def Row (z y H : ℕ) : Prop :=
  ∃ w : BWord, w.length = 278 ∧ ones w = 13 ∧ numerator w = H ∧
    H + 3 ^ 13 * y ≡ 2 ^ 278 * z [MOD 3 ^ 14]

inductive Packet (z y : ℕ) : ℕ → ℕ → Prop
  | nil : Packet z y 0 0
  | add {j H a : ℕ} : Packet z y j H → Row z y a → Packet z y (j + 1) (H + a)

def low (k : ℕ) (w : BWord) : ℕ := 3 ^ (13 - k) * numerator w

def Extension (z y : ℕ) : Prop :=
  ∀ {t k : ℕ} {w : BWord}, t ≤ 155 → allowed t k → w.length = t → ones w = k →
    ∃ a b : ℕ, Row z y a ∧ a = low k w + 2 ^ t * b ∧ a ≤ charge t k * scale

theorem reserve_step {s t k j H a : ℕ} (hk : s + k ≤ t)
    (hH : H ≤ (117000 * j + reserve s) * scale) (ha : a ≤ charge t k * scale) :
    H + a ≤ (117000 * (j + 1) + reserve t) * scale := by
  apply (Nat.add_le_add hH ha).trans
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by have := charge_bound hk; omega)

theorem final_bound {t H : ℕ} (h : H ≤ (117000 * 7 + reserve t) * scale) :
    H ≤ 969000 * scale := by
  exact h.trans (Nat.mul_le_mul_right _ (by have := reserve_max t; omega))

end CollatzLocal.Narrow.Adaptive
end
