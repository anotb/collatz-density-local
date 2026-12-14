module

public import Level.Count.Estimate.TwinClaimCell
public import Level.Count.Estimate.TwinClaimPrice
public import Level.Count.Arc.ArcBank

/-!
# Testing a pair of angular and binary intervals

One residue suffices for all lifts of a binary address. Any depths
below the price row must fail the integer test. Row 146 means that
no depth can occur and no Fourier estimate is needed.
-/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open LiftCycle Twin
open Trace (rotation)
open PowerGuard (Trial)

variable {u i l h b r n δ k s : ℕ} {neg : Bool} {a : ℤ} {β : ℝ}

def address (h : ℕ) (neg : Bool) (r : ℕ) : ℕ :=
  let x := residue (2 ^ h) r h
  if neg then 2 ^ h - x else x

theorem address_eq (hr : r < 2 ^ h) (hf : Fits h neg r b) :
    (2 : ℤ) ^ h ∣ b - (address h neg r : ℤ) := by
  have hx : (2 : ℤ) ^ h ∣ ((3 : ℤ) ^ r - (3 ^ r % 2 ^ h : ℕ)) := by
    refine ⟨((3 ^ r / 2 ^ h : ℕ) : ℤ), ?_⟩
    have hh := congrArg (fun m : ℕ => (m : ℤ)) (Nat.mod_add_div (3 ^ r) (2 ^ h))
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at hh
    omega
  unfold Fits signed at hf
  simp only [address, residue_eq hr]
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hf ⊢
    simpa only [sub_add_sub_cancel] using dvd_add hf hx
  | true =>
    simp only [↓reduceIte] at hf ⊢
    rw [Nat.cast_sub (Nat.mod_lt _ (by positivity)).le, Nat.cast_pow, Nat.cast_ofNat]
    have hy := dvd_sub (dvd_neg.mpr (dvd_add hf hx)) (dvd_refl ((2:ℤ)^h))
    convert hy using 1
    ring

theorem measured (hh : h ≤ 61) (hr : r < 2 ^ h)
    (hc : Crate.Check u i l h (address h neg r) k)
    (e : Trial s u a β) (hs : s ≤ 145) (hq : Admitted u s a)
    (ha : At i l ((2 : ℝ)^u * a / 3^s)) (hb : (2 : ℤ)^61 ∣ a + b * 3^s)
    (hf : Fits h neg r b) : k ≤ s := by
  have hd : (2:ℤ)^h ∣ a + b * 3^s := dvd_trans (pow_dvd_pow _ hh) hb
  refine Crate.sound hc e hs hq ?_ ha.1 ha.2
  have ht := dvd_sub hd (dvd_mul_of_dvd_left (address_eq hr hf) ((3:ℤ)^s))
  convert ht using 1
  ring

def admissible (u δ i l h : ℕ) (neg : Bool) (r k n : ℕ) (p : Ticket) : Bool :=
  decide (22 ≤ k ∧ r < 2 ^ h) &&
    Crate.check u i l h (address h neg r) k && (decide (145 < k) || test n δ k p)

theorem leaf (hh : h ≤ 61) (hu : n ≤ u + h) (hn : n ≤ 294)
    (e : admissible u δ i l h neg r k n (ticket (rotation i l u neg r) l n) = true) :
    Cell u δ i l h neg r := by
  simp only [admissible, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
  intro s a β trial hs hq ha b hb hf
  obtain ⟨⟨⟨hk, hr⟩, he⟩, ht⟩ := e
  have hl := measured hh hr he trial hs hq ha hb hf
  rcases ht with bad|ht
  · omega
  exact apply_test trial hk hl hf (dvd_trans (pow_dvd_pow _ hh) hb) ha.centre hu hn ht

end CollatzLocal.Narrow.TwinClaim
end
