module
public import D37RebillPacket

/-! Packet checks for both stopped count vectors, at a common sequence of dates. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 35000


open Prefix
open Cascade (bead)
open Relax.Paid.Packet (same)

def roll (h : ℕ) (x : Pack.Row) : ℕ → Pack.Row
  | 0 => x
  | k+1 => Pack.advance (h+k+2) (edge (h+k+1)) (roll h x k)

def group (t h i : ℕ) (x y : Pack.Row) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let a := bead t (i+n)
    (decide (Frame a ∧ h ≤ a.H) &&
      checkRow a (roll h x (a.H-h)) (roll h y (a.H-h))) &&
      group t h i x y n

def block (t h i k n : ℕ) (x y u v : Pack.Row) : Bool :=
  ((same (roll h x k) u && same (roll h y k) v) && decide (h+k ≤ 10000)) &&
    group t h i x y n

structure Seen (t h i : ℕ) (x y : Pack.Row) : Prop where
  state : Cert (fun _ => 1) 0 h x
  weighted : Cert (factor palette) 24 h y
  rows : ∀ j < i, Tested (bead t j)

variable {t h i k j n : ℕ} {x y u v : Pack.Row}

theorem Cert.roll {F : BWord → ℝ} {k' : ℕ} (hx : Cert F k' h x) (q : Weight F)
    (hk : h+k ≤ 10000) : Cert F k' (h+k) (Crest.roll h x k) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Crest.roll]
    exact (ih (by omega)).advance q (by omega)

private theorem same_result (h : same x y = true) : x = y := by
  cases x
  cases y
  simpa only [same,Bool.and_eq_true,decide_eq_true_eq,Pack.Row.mk.injEq] using h

private theorem read_group (hx : Seen t h i x y) (hg : group t h i x y n = true)
    (hl : i ≤ j) (hr : j < i+n) : Tested (bead t j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [group] at hg
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
    rcases eq_or_ne j (i+n) with rfl|he
    · obtain ⟨⟨⟨hs,hb⟩,ha⟩,_⟩ := hg
      have hm : (bead t (i+n)).H ≤ 10000 := hs.2.2.2.2.1
      have hb' := Nat.add_sub_of_le hb
      have hm' := hb'.trans_le hm
      have h1 := hx.state.roll unit_weight hm'
      have h2 := hx.weighted.roll (has_weight sound) hm'
      rw [hb'] at h1 h2
      exact ⟨hs,_,_,h1,h2,ha⟩
    exact ih hg.2 (by omega)

theorem Seen.start (t : ℕ) : Seen t 24 0 (roll 0 Pack.init 24) initialRow :=
  ⟨Crest.start.roll unit_weight (by decide : 0+24 ≤ 10000),launched,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Seen.step (hx : Seen t h i x y) (hv : block t h i k n x y u v = true) :
    Seen t (h+k) (i+n) u v := by
  simp only [block,Bool.and_eq_true,decide_eq_true_eq] at hv
  rw [← same_result hv.1.1.1,← same_result hv.1.1.2]
  refine ⟨hx.state.roll unit_weight hv.1.2,hx.weighted.roll (has_weight sound) hv.1.2,?_⟩
  intro j hj
  by_cases hj' : j < i
  · exact hx.rows j hj'
  exact read_group hx hv.2 (not_lt.mp hj') hj

#print axioms Seen.start
#print axioms Seen.step

end CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
end

