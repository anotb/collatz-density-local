module

public import Level.Count.Estimate.TwinClaimGroup

/-!
# Separate the length of the price test from the precision of its address

Learning one more bit of the address can exclude a small conductor without
requiring an additional time step. All earlier rows are still valid for
both children. The computation can use whichever of those rows gives the
least upper bound.
-/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim.History
open LiftCycle Twin
open Trace (bank bank_ok rotation twist_period)

abbrev Rows := ℕ → Ticket

variable {u i l h δ r b f bits rest : ℕ} {neg : Bool} {p : Ticket}
  {ports : List (ℕ × ℕ)} {q : Rows}

def Correct (i l u h : ℕ) (neg : Bool) (r : ℕ) (q : Rows) : Prop :=
  ∀ t ≤ h, q t = ticket (rotation i l u neg r) l (u + t)

theorem Correct.sibling (e : Correct i l u h neg r q) (hh : 3 ≤ h) :
    Correct i l u h neg (r + period h) q := by
  intro t ht
  rw [e t ht]
  apply ticket_ext
  intro k hk j
  rw [rotation, rotation, twist_period hh (by omega : k + 1 - u ≤ h)]

def add (i l u h : ℕ) (neg : Bool) (r : ℕ) (q : Rows) : Rows :=
  fun t => if t = h + 1 then follow bank i l u h neg r (q h) else q t

theorem Correct.added (e : Correct i l u h neg r q) (hl : u + h < 294) :
    Correct i l u (h + 1) neg r (add i l u h neg r q) := by
  intro t ht
  unfold add
  split
  next he =>
    obtain ⟨b, hf⟩ := exists_address neg (h + 1) r (by omega)
    rw [he, e h le_rfl]
    exact next_eq bank_ok hf hl (by omega) i l
  exact e t (by omega)

def grow (u δ i l : ℕ) (neg : Bool) (ports : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → Rows → ℕ → Option ℕ
  | 0, _, _, _, _ => none
  | f + 1, h, r, q, bits =>
    let tag := bits % 256
    let tail := bits >>> 16
    if tag = 1 then
      if (h + 1, r) ∈ ports then some tail else none
    else
      let next := add i l u h neg r q
      if tag = 0 then
        (grow u δ i l neg ports f (h + 1) r next tail).bind fun left =>
          grow u δ i l neg ports f (h + 1) (r + period (h + 1)) next left
      else
        let t := (bits >>> 8) % 256
        if decide (t ≤ h + 1) && admissible u δ i l (h + 1) neg r tag (u + t) (next t)
          then some tail else none

private theorem unbind {α β : Type} {p : Option α} {g : α → Option β} {y : β}
    (h : p.bind g = some y) : ∃ x, p = some x ∧ g x = some y := by
  cases p with
  | none => contradiction
  | some z => exact ⟨z, rfl, h⟩

theorem grow_sound (hx : Ends u δ i l neg ports)
    (hh : 2 ≤ h) (hu : u + h + f ≤ 294) (hl : h + f ≤ 61)
    (hp : Correct i l u h neg r q)
    (hw : grow u δ i l neg ports f h r q bits = some rest) :
    Cell u δ i l (h + 1) neg r := by
  induction f generalizing h r q bits rest with
  | zero =>
    rw [grow] at hw
    contradiction
  | succ f ih =>
    have he := hp.added (by omega)
    rw [grow] at hw
    dsimp only at hw
    split at hw
    · split at hw
      · exact hx.use (by assumption)
      contradiction
    split at hw
    · obtain ⟨m, hm, hm'⟩ := unbind hw
      have hh' : 3 ≤ h + 1 := by omega
      exact Cell.split hh' (ih (by omega) (by omega) (by omega) he hm)
        (ih (by omega) (by omega) (by omega) (he.sibling hh') hm')
    split at hw
    next hw' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
      obtain ⟨ht'', ht'⟩ := hw'
      rw [he _ ht''] at ht'
      exact leaf (by omega) (by omega) (by omega) ht'
    contradiction

def run (u δ i l h : ℕ) (neg : Bool) (r f : ℕ)
    (ports : List (ℕ × ℕ)) (p : Ticket) (bits : ℕ) : Bool :=
  decide (2 ≤ h ∧ u + h + f ≤ 294 ∧ h + f ≤ 61) &&
    ((grow u δ i l neg ports f h r (traceTo i l u neg r p) bits) == some 0)

theorem run_cell (hp : p = warm i l u) (hx : Ends u δ i l neg ports)
    (hw : run u δ i l h neg r f ports p bits = true) :
    Cell u δ i l (h + 1) neg r := by
  simp only [run, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  refine grow_sound hx hw.1.1 hw.1.2.1 hw.1.2.2 ?_ hw.2
  exact fun _ _ => traceTo_eq hp (by omega) neg r

def verify (u δ i l : ℕ) (p : Ticket) : List Branch → Bool
  | [] => true
  | a :: xs =>
    run u δ i l a.h a.neg a.r (59 - a.h) a.ports p a.bits && verify u δ i l p xs

theorem verify_sound {xs : List Branch} (hp : p = warm i l u)
    (he : verify u δ i l p xs = true)
    (hx : postponed u δ i l xs) : proved u δ i l xs := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih =>
    rw [verify, Bool.and_eq_true] at he
    rw [postponed] at hx
    rw [proved]
    exact ⟨run_cell hp hx.1 he.1, ih he.2 hx.2⟩

end CollatzLocal.Narrow.TwinClaim.History
end
