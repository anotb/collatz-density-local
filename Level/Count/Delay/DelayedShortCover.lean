module

public import Level.Count.Delay.DelayedShortCost
public import Level.Count.Delay.DelayedShortRow
public import Level.Count.Shift.WalshPrice

/-!
# Soundness of the short interval check

On an interval near zero, the possible angle forces a lower bound
on the depth.  Farther out an ordinary unsigned prefix often already
suffices.  In that case all later delays reuse that single prefix.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short
open Finset CollatzPosDens ArcInteger Five Five.Marked
open Five.Baby (checkTo_sound)
noncomputable section

variable {s u i l q d n j : ℕ} {a : ℤ} {p : ℝ}

def Success (s u : ℕ) (a : ℤ) : Prop :=
  ∃ n ≤ delayCut s,
    ∑ j ∈ range (n + 1), delayCharge (2 ^ u * (a : ResidueGroup s)) n j ≤ 0.999

open scoped Real

private theorem half_turn (i l t k : ℕ) (p : ℝ) :
    circle (mixR p (rad (i + 2 ^ (l + t)) l t k) (rad (i + 2 ^ (l + t) + 1) l t k)) =
      -circle (mixR p (rad i l t k) (rad (i + 1) l t k)) := by
  have he : mixR p (rad (i + 2 ^ (l + t)) l t k) (rad (i + 2 ^ (l + t) + 1) l t k) =
      mixR p (rad i l t k) (rad (i + 1) l t k) + π * (3 ^ k : ℕ) := by
    unfold mixR rad
    push_cast
    rw [pow_succ]
    field_simp
    <;> ring
  have hπ : Complex.I * ((π * (3 ^ k : ℕ) : ℝ) : ℂ) =
      ((3 ^ k : ℕ) : ℂ) * (π * Complex.I) := by push_cast; ring
  have ho : Odd ((3 : ℕ) ^ k) := (show Odd (3 : ℕ) by decide).pow
  rw [he, circle, circle, Complex.ofReal_add, mul_add, Complex.exp_add, hπ,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I, ho.neg_one_pow, mul_neg_one]

private theorem interp_reflect (p : ℝ) (a b : State) :
    interp p (reflect a b) = interp p a - interp p b := by
  simp only [interp, reflect, blend, val, value, Column.asPoint, Baby.coord, Int.cast_sub]
  ring

/-- Reflecting the exact left input about its approximant keeps its error.
This reuses the ordinary rounded child with the full signed-step precision. -/
theorem mirror_bound (ha : Odd a) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : (2 : ℝ) ^ u * a / 3 ^ s = (i + p) / 2 ^ l) :
    Encloses (-(2 ^ u * (a : ResidueGroup s))) p (u + 1) (mirror i l u) := by
  let x := -(2 ^ u * (a : ResidueGroup s))
  have hx : Encloses x p u (Short.prefix i l u) := prefix_bound ha hp hp' he le_rfl
  obtain ⟨b,_, ho, hb⟩ := odd_lift s ha
  have ho' := Nat.odd_iff.mp ho
  have ht : Matches x (i + 2 ^ (l + u)) l p u := by
    simpa [ho'] using match_lift hb he (show 1 ≤ 17 by decide) (show u < u + 1 by omega)
  intro j hj
  let A := if j ≤ u then Short.prefix i l u j else zero
  let B := if j = 0 then zero else Short.prefix i l u (j - 1)
  let X := if j ≤ u then entry s u j x else 0
  let Y := if j = 0 then 0 else entry s u (j - 1) x
  have he' : entry s (u + 1) j x = X / 2 + Five.Residual.turn x u (j - 1) * Y / 2 := by
    rw [← push_entry, Five.Residual.push]
    unfold X Y
    split_ifs <;> simp [mul_comm]
  have hA : ‖(2 * interp p A - X) - interp p A‖ ≤ width A := by
    rw [show 2 * interp p A - X - interp p A = interp p A - X by ring, norm_sub_rev]
    unfold X A
    split
    · exact hx _ ‹_›
    · exact enclose_zero _
  have hB : ‖Y - interp p B‖ ≤ width B := by
    unfold Y B
    split
    · exact enclose_zero _
    · exact hx _ (by omega)
  have hm : mirror i l u j = reflect A (step i l u j A B) := rfl
  change ‖entry s (u + 1) j x - interp p (mirror i l u j)‖ ≤ _
  rw [he', ht (j - 1), half_turn, hm, interp_reflect, norm_sub_rev]
  refine le_trans ?_ (step_bound hp hp' i l u j A B hA hB)
  apply le_of_eq
  congr 1
  ring

def Eligible (d n : ℕ) : Prop :=
  (41 ≤ d ∧ d ≤ 46 ∧ n ≤ 61) ∨ (d = 92 ∧ n ≤ 16)

theorem fare_bound (he : Eligible d n) (hs : d ≤ s) (hj : j ≤ n) :
    (if j < s then delayWeight s / delayWeight (s - j) else 0) ≤ (fare d j : ℝ) / K := by
  split
  next h =>
    have hm : j < max d (j + 1) := by omega
    have hc : PacketPrice (max d (j + 1)) j K (fare d j) := by
      rcases he with ⟨h₁, h₂, h₃⟩ | ⟨rfl, h₂⟩
      · have hv := prices (d - 41) (by omega) j (by omega)
        rwa [show 41 + (d - 41) = d by omega] at hv
      · rw [max_eq_left (by omega : j + 1 ≤ 92)]
        exact late_prices _ (by omega)
    have hp := hc.bound (by decide)
    rw [if_pos hm] at hp
    exact (delayRatio_le (by omega : max d (j + 1) ≤ s) hm.le).trans hp
  next => positivity

theorem cost_bound {r : ℕ → State} (he : Eligible d n) (hs : d ≤ s)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : Encloses (-(2 ^ u * (a : ResidueGroup s))) p n r)
    (hc : test d n r = true) : Success s u a := by
  have hd := D_pos
  have hk : (0 : ℝ) < K := by norm_num [K]
  refine ⟨n, by unfold delayCut; unfold Eligible at he; omega, ?_⟩
  let f (j : ℕ) := (radius (r j) + (r j).err) * fare d j
  have hsum : 1000 * tally f (n + 1) ≤ 999 * D * K := of_decide_eq_true hc
  have hreal : 1000 * (tally f (n + 1) : ℝ) ≤ 999 * (D : ℝ) * K := by exact_mod_cast hsum
  refine le_trans ?_ (show (tally f (n + 1) : ℝ) / (D * K) ≤ 0.999 by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < D * K)]
    linarith only [hreal])
  rw [tally_eq, Nat.cast_sum, sum_div]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range_succ_iff.mp hj
  rw [← delayCharge_neg, delayCharge_eq]
  have hx : ‖entry s n j (-(2 ^ u * (a : ResidueGroup s)))‖ ≤
      ((radius (r j) + (r j).err : ℕ) : ℝ) / D := by
    apply (norm_le_norm_sub_add _ (interp p (r j))).trans
    rw [Nat.cast_add, add_comm (radius _ : ℝ), add_div]
    exact add_le_add (hr _ hj') (blend_le hp hp' (lo_le _) (hi_le _))
  have hy : 0 ≤ (if j < s then delayWeight s / delayWeight (s - j) else 0) := by
    split
    · exact div_nonneg (delayWeight_pos _).le (delayWeight_pos _).le
    · exact le_rfl
  refine (mul_le_mul hx (fare_bound he hs hj') hy (by positivity)).trans_eq ?_
  unfold f
  rw [div_mul_div_comm, Nat.cast_mul]

def Cell (θ : ℝ) (i l : ℕ) : Prop :=
  (i : ℝ) / 2 ^ l ≤ θ ∧ θ ≤ ((i : ℝ) + 1) / 2 ^ l

theorem Cell.point {θ : ℝ} (h : Cell θ i l) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ θ = (i + p) / 2 ^ l := by
  have hp : (0 : ℝ) < 2 ^ l := by positivity
  refine ⟨θ*2 ^ l - i, sub_nonneg.mpr ((div_le_iff₀ hp).mp h.1), ?_, ?_⟩
  · exact sub_le_iff_le_add'.mpr ((le_div_iff₀ hp).mp h.2)
  rw [add_sub_cancel, mul_div_cancel_right₀ _ hp.ne']

theorem Cell.depth_le (h : Cell ((2 : ℝ) ^ u * a / 3 ^ s) i l)
    (ha : 0 < a) (hs : 41 ≤ s) (hq : (i + 1) * 2 ^ q ≤ 2 ^ l) : depth u q ≤ s := by
  have hb : (2 : ℝ) ^ u * a / 3 ^ s ≤ 1 / 2 ^ q := by
    apply h.2.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hq
  have hr : (2 : ℕ) ^ (u + q) ≤ 3 ^ s := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_right_comm,
      ← pow_add] at hb
    have ho : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
    exact_mod_cast (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 ^ (u + q)) ho).trans hb
  have hw : 200 * (u + q) ≤ 317 * s := by
    apply (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
    rw [Nat.mul_comm 200, pow_mul, pow_mul]
    refine (Nat.pow_le_pow_left hr 200).trans ?_
    rw [← pow_mul, Nat.mul_comm s, pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  unfold depth
  omega

def Covered (d i l : ℕ) : Prop :=
  ∀ {s u : ℕ} {a : ℤ}, 41 ≤ s → Odd a → 0 < a → 1 ≤ u →
    (u ≤ 60 ∨ (d = 41 ∧ 61 ≤ u) ∨ (d = 92 ∧ 145 ≤ u)) →
    Cell ((2 : ℝ) ^ u * a / 3 ^ s) i l → Success s u a

theorem join (hL : Covered d (2 * i) (l + 1)) (hR : Covered d (2 * i + 1) (l + 1)) :
    Covered d i l := by
  intro s u a hs ha ha' hu hw hx
  have he (x : ℝ) : x / 2 ^ l = 2 * x / 2 ^ (l + 1) := by rw [pow_succ]; ring
  rcases le_total ((2 : ℝ) ^ u * a / 3 ^ s) ((2 * (i : ℝ) + 1) / 2 ^ (l + 1)) with h | h
  · apply hL hs ha ha' hu hw
    unfold Cell
    push_cast
    exact ⟨by rw [← he]; exact hx.1, h⟩
  apply hR hs ha ha' hu hw
  unfold Cell
  push_cast
  refine ⟨h, ?_⟩
  rw [show 2 * (i : ℝ) + 1 + 1 = 2 * ((i : ℝ) + 1) by ring, ← he]
  exact hx.2

def stop (d n : ℕ) := if d = 41 then n - 1 else 60

def certified (d i l q n : ℕ) : Bool :=
  decide ((i + 1) * 2 ^ q ≤ 2 ^ l ∧
    (d = 0 ∨ (d = 41 ∧ 1 ≤ n ∧ n ≤ 61) ∨ (d = 92 ∧ n ≤ 16))) &&
  signedTo i l q (stop d n) &&
  (decide (d = 0) || test d n (Short.prefix i l n))

theorem certify (h : certified d i l q n = true) : Covered d i l := by
  intro s u a hs ha ha' hu hw hx
  obtain ⟨p, hp, hp', he⟩ := hx.point
  simp only [certified, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq, hd⟩, hsig⟩, hpre⟩ := h
  by_cases ht : u ≤ stop d n
  · have hb := checkTo_sound hsig (show u - 1 < stop d n by omega)
    change signed i l q (u - 1 + 1) = true at hb
    rw [Nat.sub_add_cancel hu] at hb
    have hm : Eligible (depth u q) (u + 1) := by
      left
      unfold depth
      unfold stop at ht
      split at ht <;> omega
    exact cost_bound hm (hx.depth_le ha' hs hq) hp hp' (mirror_bound ha hp hp' he) hb
  have hs' : d ≤ s := by
    unfold stop at ht
    by_cases hv : d = 92
    · rw [if_neg (by omega : d ≠ 41)] at ht
      have hv' : 145 ≤ u := by omega
      have hd' : (2 : ℝ) ^ u * a / 3 ^ s ≤ 1 := by
        refine hx.2.trans ?_
        rw [div_le_iff₀ (by positivity), one_mul]
        have ho : i + 1 ≤ 2 ^ l :=
          (Nat.le_mul_of_pos_right _ (by positivity : (0 : ℕ) < 2 ^ q)).trans hq
        exact_mod_cast ho
      rw [div_le_iff₀ (by positivity), one_mul] at hd'
      have ho : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
      have hn : (2 : ℝ) ^ 145 ≤ 3 ^ s :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hv').trans
          ((le_mul_of_one_le_right (by positivity) ho).trans hd')
      have hn' : (2 : ℕ) ^ 145 ≤ 3 ^ s := by exact_mod_cast hn
      by_contra hh
      have hf := hn'.trans (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show s ≤ 91 by omega))
      exact (by decide +kernel : ¬ (2 : ℕ) ^ 145 ≤ 3 ^ 91) hf
    omega
  have he' : Eligible d n := by unfold stop at ht; unfold Eligible; split at ht <;> omega
  have hun : n ≤ u := by unfold stop at ht; split at ht <;> omega
  have hpre' := hpre.resolve_left (by unfold Eligible at he'; omega)
  exact cost_bound he' hs' hp hp' (prefix_bound ha hp hp' he hun) hpre'

end
end CollatzLocal.Narrow.Delayed.Short
end
