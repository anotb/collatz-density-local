module

public import Level.Schedules.Warm
public import Level.Five.Sweep

/-!
# Routing with the shorter warm phase

The entropy argument for a complete sweep works at any input
precision above the target. Replay the same update for 301 passes.
-/

@[expose] public section
namespace FourRoute.Sweep.Wide

/-- Lower bounds may be weakened at each pass. -/
def Step (P : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ {n e : ℕ} {d d' : ℝ}, 132643 ≤ n → after n < 10000000 →
    (1328927 / 1000) ≤ d → d' ≤ gain n d → P n e d → P (after n) (e + duration n) d'

private def nextBound (n a : ℕ) : ℕ :=
  a + 9 * (a - (209000000 + 20 * blocks n)) / 500

private theorem round_le {n a : ℕ} (h : 209000000 + 20 * blocks n ≤ a) :
    (nextBound n a : ℝ) / 1000000 ≤ gain n (a / 1000000) := by
  let v := 9 * (a - (209000000 + 20 * blocks n))
  have he := Nat.div_mul_le_self v 500
  have ht : ((v / 500 : ℕ) : ℝ) * 500 ≤ (v : ℝ) := by exact_mod_cast he
  have hv : (v : ℝ) = 9 * ((a : ℝ) - (209000000 + 20 * blocks n)) := by
    unfold v
    push_cast [Nat.cast_sub h]
    rfl
  rw [hv] at ht
  rw [gain, show nextBound n a = a + v / 500 from rfl, Nat.cast_add]
  linarith only [ht]

private def replay : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, e, a =>
    decide (n = 1336091 ∧ e = 863739796 ∧ a = 240793464065)
  | k + 1, n, e, a =>
    decide (132643 ≤ n ∧ after n < 10000000 ∧ 1328927000 ≤ a ∧
      209000000 + 20 * blocks n ≤ a) &&
    replay k (after n) (e + duration n) (nextBound n a)

private theorem sound {P : ℕ → ℕ → ℝ → Prop} (hs : Step P) {k n e a : ℕ}
    (h : replay k n e a = true) (hp : P n e (a / 1000000)) :
    P 1336091 863739796 (240793464065 / 1000000) := by
  induction k generalizing n e a with
  | zero =>
    simp only [replay, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simpa only [Nat.cast_ofNat] using hp
  | succ k ih =>
    simp only [replay, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hN, ha, hcost⟩, hnext⟩ := h
    have ha' : 1328927000 ≤ (a : ℝ) := by exact_mod_cast ha
    exact ih hnext (hs hn hN (by linarith only [ha']) (round_le hcost) hp)

private theorem certificate : replay 301 132643 607836582 1328927000 = true := by
  decide +kernel

theorem finish {P : ℕ → ℕ → ℝ → Prop} (hs : Step P) (hi : P 132643 607836582 (1328927 / 1000)) :
    P 1336091 863739796 (240793464065 / 1000000) := by
  apply sound hs certificate
  convert hi using 1
  norm_num

theorem pass (q : ℕ) (G : ℕ → Prop) : Step (BadReal q G) := by
  intro n e d d' _ hN _ hdd h
  refine ⟨h.1.trans_le (by unfold after; omega), ?_⟩
  intro y hy ha
  obtain ⟨f, hf, hs⟩ := laws_initial hy ha
  exact hdd.trans (budget (laws_extend q G) (laws_terminal h) h.1 hN hf hs)

end FourRoute.Sweep.Wide

namespace FourRoute.Wide

/-- At the checked precision the full warm schedule needs only the
relative-density bound and acceptance of the prescribed odd residues. -/
theorem warm_target {q : ℕ} (hq : q = 99652) {G : ℕ → Prop} (S : Finset (ZMod (3 ^ q)))
    (hd : 3 ^ q ≤ 2 ^ 30 * S.card)
    (hS : ∀ v : ℕ, Odd v → (v : ZMod (3 ^ q)) ∈ S → G v) :
    BadReal q G 132643 607836582 (1328927 / 1000) := by
  have h := initial_bound S hd hS
  subst q
  exact warm h

theorem warm_odd {q : ℕ} (hq : q = 99652) (S : Finset (ZMod (3 ^ q)))
    (hd : 3 ^ q ≤ 2 ^ 30 * S.card) :
    BadReal q (fun v => Odd v ∧ (v : ZMod (3 ^ q)) ∈ S) 132643 607836582 (1328927 / 1000) :=
  warm_target hq S hd (fun _ ho hv => ⟨ho, hv⟩)

/-- Almost every target class is admissible after 301 sweeps. -/
theorem mostly {q : ℕ} (hq : q = 99652)
    (S : Finset (ZMod (3 ^ q))) (hd : 3 ^ q ≤ 2 ^ 30 * S.card) :
    BadReal q (fun v => Odd v ∧ (v : ZMod (3 ^ q)) ∈ S)
      1336091 863739796 (240793464065 / 1000000) :=
  Sweep.Wide.finish (Sweep.Wide.pass _ _) (warm_odd hq S hd)

end FourRoute.Wide
end
