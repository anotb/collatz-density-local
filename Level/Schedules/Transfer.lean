module

public import Level.Growth.Lift
public import Level.Schedules.Defs
public import Level.Five.LiftStart

/-!
# From a single reachable digit to large failure deficits

Each descending band has a positive number of repetitions. Starting
in any one successful digit therefore gives the final bound in every
unit digit. At 690 thousandths this leaves a strict minority for
failure, and the ascending bands can start from the opposite bound.
-/

@[expose] public section

namespace FourRoute.Wide

open Finset Real
open Route (P fiber fiber_compl loss)

/-- Descend from one specified digit to an arbitrary unit digit. -/
private theorem good_band (H : Book) {q n e a b k m R L Z g : ℕ} {G : ℕ → Prop} {y z : ℤ}
    (hb : PriceBand a b n k m R L Z g) (hq : q < n)
    (hy : ¬ (3 : ℤ) ∣ y) (hz : ¬ (3 : ℤ) ∣ z)
    (hs : GoodAt q G n e ((b : ℝ) / 1000) y) :
    GoodAt q G (n + 10 * k) (e + k * (m + 92)) ((a : ℝ) / 1000) z := by
  let Y : ℕ → ℤ := fun i => if i = 0 then y else z
  have hY (i : ℕ) : ¬ (3 : ℤ) ∣ Y i := by
    unfold Y
    split
    · exact hy
    · exact hz
  let F := fun i : ℕ =>
    fiber (n + 10 * i) (Can q G (n + 10 * i) (e + i * (m + 92))) (Y i)
  let d := fun i : ℕ => loss (n + 10 * i) (F i).card
  have hbase : (F 0).Nonempty ∧ d 0 ≤ (b : ℝ) / 1000 := by
    simpa only [d, F, Y, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, ite_true, GoodAt] using hs
  have hstep (i : ℕ) (hi : i < k) (hF : (F i).Nonempty) :
      (F (i + 1)).Nonempty ∧ d (i + 1) ≤ d i ∧
        ((a : ℝ) / 1000 ≤ d i → d (i + 1) + (g : ℝ) / 1000000000 ≤ d i) := by
    obtain ⟨hn, _, hm, hprec⟩ := hb.precision (u := n + 10 * i) (by omega) (by omega)
    have hp := good_once H hb.check hn hm hprec (by omega : q < n + 10 * i)
      (hY i) (hY (i + 1)) (G := G) (e := e + i * (m + 92)) hF
    unfold d F
    rw [show n + 10 * (i + 1) = n + 10 * i + 10 by omega,
      show e + (i + 1) * (m + 92) = e + i * (m + 92) + (m + 92) by ring]
    exact hp
  have hne : ∀ i ≤ k, (F i).Nonempty := by
    intro i
    induction i with
    | zero => exact fun _ => hbase.1
    | succ i ih =>
      intro hi
      exact (hstep i hi (ih (Nat.le_of_succ_le hi))).1
  have hf := hne k le_rfl
  have hd := hb.descend (d := d) hbase.2 (fun i hi => (hstep i hi (hne i hi.le)).2)
  have hk : Y k = z := ite_eq_right (Nat.ne_of_gt hb.1)
  unfold d F at hd
  unfold F at hf
  rw [hk] at hf hd
  exact ⟨hf, hd⟩

theorem good_step (H : Book) (q : ℕ) (G : ℕ → Prop) : Warm.Step false (Good q G) := by
  intro a b n e k m R L Z g hb h
  change Good q G n e b at h
  change Good q G (n + 10 * k) (e + k * (m + 92)) a
  obtain ⟨hq, ⟨y, hy, hs⟩, _⟩ := h
  have hall (z : ℤ) (hz : ¬ (3 : ℤ) ∣ z) := good_band H hb hq hy hz hs
  exact ⟨by omega, ⟨y, hy, hall y hy⟩, fun _ => hall⟩

/-- At the turn, a deficit of at most 690 thousandths gives a strict majority. -/
theorem price_majority {n k : ℕ} (hk : 0 < k) (h : loss n k ≤ 690 / 1000) :
    P n < 2 * k := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hl : loss n k < log 2 := h.trans_lt (by linarith only [log_two_gt_d9])
  have hlt : (P n : ℝ) / k < 2 := lt_of_not_ge fun he =>
    hl.not_ge (log_le_log (by norm_num) he)
  exact_mod_cast (div_lt_iff₀ hkr).mp hlt

/-- The rest is either empty or has deficit strictly above 690 thousandths. -/
theorem price_turn {n k l : ℕ} (hk : 0 < k) (h : loss n k ≤ 690 / 1000)
    (hkl : k + l ≤ P n) : l = 0 ∨ 690 / 1000 < loss n l := by
  rcases eq_zero_or_pos l with hl | hl
  · exact Or.inl hl
  right
  by_contra! he
  have hu := price_majority hk h
  have hv := price_majority hl he
  omega

/-- Both success fibers occupy more than half their digits at the turn. -/
theorem good_to_bad {q n e : ℕ} {G : ℕ → Prop} :
    Good q G n e 690 → Bad q G n e 690 := by
  intro h
  refine ⟨h.1, ?_⟩
  intro y hy hne
  obtain ⟨ha, hd⟩ := h.2.2 le_rfl y hy
  rw [show ((690 : ℕ) : ℝ) = 690 by norm_num] at hd ⊢
  have hh := price_turn ha.card_pos hd (fiber_compl n (Can q G n e) y).le
  exact (hh.resolve_left (ne_of_gt hne.card_pos)).le

theorem bad_step (H : Book) (q : ℕ) (G : ℕ → Prop) : Warm.Step true (Bad q G) := by
  intro a b n e k m R L Z g hb h
  change BadReal q G n e ((a : ℝ) / 1000) at h
  have hi : ∀ i ≤ k, BadReal q G (n + 10 * i) (e + i * (m + 92))
      ((a : ℝ) / 1000 + (i : ℝ) * ((g : ℝ) / 1000000000)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.cast_zero, zero_mul, add_zero]
        using h
    | succ i ih =>
      intro hik
      obtain ⟨hn, _, hm, hprec⟩ := hb.precision (u := n + 10 * i) (by omega) (by omega)
      have hnext := price_bad_step H (ih (Nat.le_of_succ_le hik)) hb.check hn hm hprec
        (le_add_of_nonneg_right (by positivity))
      rw [show n + 10 * (i + 1) = n + 10 * i + 10 by omega,
        show e + (i + 1) * (m + 92) = e + i * (m + 92) + (m + 92) by ring,
        show (a : ℝ) / 1000 + ((i + 1 : ℕ) : ℝ) * ((g : ℝ) / 1000000000) =
          (a : ℝ) / 1000 + (i : ℝ) * ((g : ℝ) / 1000000000) + (g : ℝ) / 1000000000 by
          push_cast
          ring]
      exact hnext
  exact (hi k le_rfl).mono hb.increment


private theorem start_loss {n k : ℕ} (hd : P n ≤ 2 ^ 30 * k) :
    0 < k ∧ loss n k ≤ 20795 / 1000 := by
  have hp : 0 < P n := by unfold P; positivity
  have hk : 0 < k := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hd
    exact hp.not_ge hd
  refine ⟨hk, ?_⟩
  have h : (P n : ℝ) / k ≤ 2 ^ 30 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < k)).2
    exact_mod_cast hd
  unfold loss
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_pow]
  norm_num
  linarith only [log_two_lt_d9]

/-- It suffices for the target to occupy a fraction 2⁻³⁰ of all residues. -/
theorem initial_bound {q : ℕ} {G : ℕ → Prop} (S : Finset (ZMod (3 ^ q)))
    (hd : 3 ^ q ≤ 2 ^ 30 * S.card)
    (hS : ∀ v : ℕ, Odd v → (v : ZMod (3 ^ q)) ∈ S → G v) :
    Good q G (q + 1) 0 20795 := by
  have hcard : P (q + 1) ≤ 2 ^ 30 * (fiber (q + 1) (Can q G (q + 1) 0) 2).card :=
    hd.trans (Nat.mul_le_mul_left _ (start_count S hS))
  obtain ⟨hk, hl⟩ := start_loss hcard
  refine ⟨by omega, ⟨2, by norm_num, card_pos.mp hk, ?_⟩, fun hf => by omega⟩
  rw [show ((20795 : ℕ) : ℝ) / 1000 = 20795 / 1000 by norm_num]
  exact hl

end FourRoute.Wide
end
