module

public import Level.Count.Header.HeaderCount
public import Level.Five.HarperData
public import Level.Five.ClassWordNum
public import Level.FixedTime.Transfer
import Mathlib.Combinatorics.Pigeonhole

/-!
# An unconditional sparse table via integer spacing

For a fixed odd count, the cleared numerator distinguishes equal-length
binary words. A first moment controls the number of numerators above the
modulus. One extra slot lets the more numerous digit serve either digit.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header
open Finset CollatzPosDens.Level.FixedTime FourRoute.Harper

def layer (d r : ℕ) : Finset BWord :=
  (allWords d).filter fun w => ones w = r

theorem mem_layer {d r : ℕ} {w : BWord} :
    w ∈ layer d r ↔ w.length = d ∧ ones w = r := by
  rw [layer, mem_filter, mem_allWords]

private theorem all_zero {w : BWord} (h : ones w = 0) :
    w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [List.length_cons, List.replicate_succ, ← ih (by simpa [ones] using h)]
    · simp [ones] at h

private theorem empty_layer (d : ℕ) :
    layer d 0 = {List.replicate d false} := by
  ext w
  rw [mem_layer, mem_singleton]
  refine ⟨fun h => (all_zero h.2).trans (by rw [h.1]), ?_⟩
  rintro rfl
  refine ⟨List.length_replicate, ?_⟩
  induction d with
  | zero => rfl
  | succ d ih => simpa [List.replicate_succ, ones] using ih

private theorem no_words (r : ℕ) : layer 0 (r+1) = ∅ := by
  ext w
  simp only [mem_layer, notMem_empty, iff_false]
  rintro ⟨h, h'⟩
  obtain rfl := List.eq_nil_of_length_eq_zero h
  simp [ones] at h'

theorem split_layer (d r : ℕ) :
    layer (d+1) (r+1) = ((layer d (r+1)).image (List.cons false)) ∪
      ((layer d r).image (List.cons true)) := by
  ext w
  cases w with
  | nil => simp [mem_layer]
  | cons b w => cases b <;> simp [mem_layer, ones]

theorem disjoint_heads (A B : Finset BWord) :
    Disjoint (A.image (List.cons false)) (B.image (List.cons true)) := by
  rw [disjoint_left]
  intro w ha hb
  obtain ⟨a, _, rfl⟩ := mem_image.mp ha
  simp at hb

theorem cons_inj (b : Bool) : Function.Injective (List.cons b) :=
  fun _ _ h => (List.cons.inj h).2

private theorem layer_card (d r : ℕ) : (layer d r).card = d.choose r := by
  induction d generalizing r with
  | zero =>
    cases r
    · simp [empty_layer]
    · rw [no_words, card_empty, Nat.choose_zero_succ]
  | succ d ih =>
    cases r
    · simp [empty_layer]
    · rw [split_layer, card_union_of_disjoint (disjoint_heads _ _),
        card_image_of_injective _ (cons_inj _), card_image_of_injective _ (cons_inj _),
        ih, ih, Nat.choose_succ_succ', add_comm]

private theorem num_zero (d : ℕ) : numerator (List.replicate d false) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [List.replicate_succ, numerator, ih]

/-- The cumulative binomial sum is a supersolution with exactly the two
coefficients of the cleared numerator recurrence. -/
private theorem layer_moment (d r : ℕ) :
    ∑ w ∈ layer d r, numerator w ≤ 2 ^ d * ball d r := by
  induction d generalizing r with
  | zero =>
    cases r
    · simp [empty_layer, numerator]
    · simp [no_words]
  | succ d ih =>
    cases r with
    | zero => simp [empty_layer, num_zero]
    | succ r =>
      rw [split_layer, sum_union (disjoint_heads _ _), sum_image (cons_inj _).injOn,
        sum_image (cons_inj _).injOn]
      simp only [numerator, sum_add_distrib, ← mul_sum]
      have eq : (∑ w ∈ layer d r, 2 ^ w.length) = d.choose r * 2 ^ d := by
        rw [sum_congr rfl (g := fun _ => 2 ^ d) (fun _ hw => by rw [(mem_layer.mp hw).1]),
          sum_const, smul_eq_mul, layer_card]
      rw [eq, ball_succ, pow_succ]
      refine (Nat.add_le_add (ih (r+1))
        (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (ih r)) _)).trans_eq ?_
      rw [ball_next]
      ring

theorem as_class (v : BWord) : numerator v = FourRoute.classNum v := by
  induction v with
  | nil => rfl
  | cons b w ih => cases b <;> simp [numerator, FourRoute.classNum, ih]

private theorem num_unit {w : BWord} (h : 0 < ones w) : ¬3 ∣ numerator w := by
  induction w with
  | nil => simp [ones] at h
  | cons b w ih =>
    cases b
    · exact ih (by simpa [ones] using h)
    intro he
    rw [numerator] at he
    have hd : 3 ∣ 2 ^ w.length := by omega
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

def survivors (d r m : ℕ) : Finset BWord :=
  (layer d r).filter fun w => numerator w < m

theorem survivors_moment {d r m : ℕ} (hm : 0 < m) :
    d.choose r - (2 ^ d * ball d r) / m ≤ (survivors d r m).card := by
  let A := layer d r
  let U := A.filter fun w => numerator w < m
  let T := A.filter fun w => ¬numerator w < m
  have ht : T.card ≤ (2 ^ d * ball d r) / m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    calc
      _ = ∑ _w ∈ T, m := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ T, numerator w := sum_le_sum fun _ hw => le_of_not_gt (mem_filter.mp hw).2
      _ ≤ ∑ w ∈ A, numerator w :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      _ ≤ _ := layer_moment d r
  have hsum : U.card + T.card = d.choose r :=
    (card_filter_add_card_filter_not (s := A) (fun w => numerator w < m)).trans (layer_card d r)
  change _ ≤ U.card
  omega

private theorem choose_digit {d r m n : ℕ} (hr : 0 < r)
    (hn : 2 * n ≤ (survivors d r m).card) :
    ∃ j, (j = 1 ∨ j = 2) ∧ ∃ V : Finset BWord, n ≤ V.card ∧
      ∀ w ∈ V, w.length = d ∧ ones w = r ∧ numerator w < m ∧ numerator w % 3 = j := by
  let U := survivors d r m
  have hsize : ({1,2} : Finset ℕ).card * n ≤ U.card := by
    rw [show ({1,2} : Finset ℕ).card = 2 by decide]
    omega
  have hf (w : BWord) (hw : w ∈ U) : numerator w % 3 ∈ ({1,2} : Finset ℕ) := by
    have h := num_unit (show 0 < ones w by rw [(mem_layer.mp (mem_filter.mp hw).1).2]; exact hr)
    rw [mem_insert, mem_singleton]
    omega
  obtain ⟨j, hj, hv⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := fun w => numerator w % 3) hf ⟨1, by simp⟩ hsize
  rw [mem_insert, mem_singleton] at hj
  refine ⟨j, hj, _, hv, ?_⟩
  intro w hw
  obtain ⟨hw', e⟩ := mem_filter.mp hw
  obtain ⟨ha, hl⟩ := mem_filter.mp hw'
  exact ⟨(mem_layer.mp ha).1, (mem_layer.mp ha).2, hl, e⟩

/-- A direct support lower bound valid for arbitrary duration and fixed weight. -/
theorem support_of_survivors {d r p n : ℕ} (hr : 0 < r)
    (hn : 2 * n ≤ (survivors d r (3 ^ (r + p))).card) :
    Support (d + 1) r p n := by
  obtain ⟨j, hj, V, hv, hw⟩ := choose_digit hr hn
  intro i hi
  have hd : ∃ t ≤ 1, j * 2 ^ t ≡ i [MOD 3] := by
    rcases hj with rfl|rfl <;> rcases hi with rfl|rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  obtain ⟨t, ht, he⟩ := hd
  let f (w : BWord) := numerator w * 2 ^ t % 3 ^ (r + p)
  have hinj : Set.InjOn f ↑V := by
    intro u hu v hv' eq
    obtain ⟨lu, ru, bu, _⟩ := hw u hu
    obtain ⟨lv, rv, bv, _⟩ := hw v hv'
    have hm : numerator u * 2 ^ t ≡ numerator v * 2 ^ t [MOD 3 ^ (r + p)] := eq
    have h := Nat.ModEq.cancel_right_of_coprime
      (((show Nat.Coprime 3 2 by decide).pow_left _).pow_right t) hm
    have hnum := h.eq_of_lt_of_lt bu bv
    rw [as_class, as_class] at hnum
    exact FourRoute.classNum_inj (lu.trans lv.symm) (ru.trans rv.symm) hnum
  refine ⟨V.image f, by rw [card_image_of_injOn hinj]; exact hv, ?_⟩
  intro x hx
  obtain ⟨w, hmem, rfl⟩ := mem_image.mp hx
  obtain ⟨hl, hwt, _, hu⟩ := hw _ hmem
  have hh : Realizes d r (r + p) (numerator w) := ⟨w, hl, hwt, Nat.ModEq.rfl⟩
  have hred : f w ≡ numerator w * 2 ^ t [MOD 3 ^ (r + p)] := Nat.mod_modEq _ _
  refine ⟨Nat.mod_lt _ (by positivity), ?_, ((hh.shift t).pad (by omega)).congr hred.symm⟩
  have hj' : numerator w ≡ j [MOD 3] := hu.trans (Nat.mod_eq_of_lt (by omega : j < 3)).symm
  have hd' := ((hred.of_dvd (dvd_pow_self 3 (by omega))).trans (hj'.mul_right _)).trans he
  exact (show f w % 3 = i % 3 from hd').trans (Nat.mod_eq_of_lt (by omega))

theorem support_of_moment {d r p n : ℕ} (hr : 0 < r)
    (hn : 2 * n + (2 ^ d * ball d r) / 3 ^ (r + p) ≤ d.choose r) :
    Support (d + 1) r p n := by
  apply support_of_survivors hr
  exact (Nat.le_sub_of_add_le hn).trans (survivors_moment (by positivity))

end CollatzLocal.Fold.Header
end
