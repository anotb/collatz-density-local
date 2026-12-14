module

public import Level.Count.Estimate.TwinClaimGuard

/-!
# Common prefixes in the dyadic partition

A terminal node names a lower conductor. The other two instructions
either split the dyadic interval or refer a specified cell to a separate
proof. A subtree can be checked from its own signed address.
-/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open LiftCycle Twin
open Trace (bank bank_ok rotation)

variable {u i l h δ r b f bits rest : ℕ} {neg : Bool} {p : Ticket}
  {ports : List (ℕ × ℕ)}

def Ends (u δ i l : ℕ) (neg : Bool) : List (ℕ × ℕ) → Prop
  | [] => True
  | (h,r)::ps => Cell u δ i l h neg r ∧ Ends u δ i l neg ps

theorem Ends.use (hp : Ends u δ i l neg ports) (hm : (h,r) ∈ ports) :
    Cell u δ i l h neg r := by
  induction ports with
  | nil => simp at hm
  | cons a ps ih =>
    obtain ⟨k,j⟩ := a
    rw [Ends] at hp
    rcases List.mem_cons.mp hm with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hp.1
    exact ih hp.2 he

def trees (u δ i l : ℕ) (neg : Bool) (ports : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → Ticket → ℕ → Option ℕ
  | 0,_,_,_,_ => none
  | f+1,h,r,p,bits =>
    let tag := bits % 256
    let tail := bits >>> 8
    if tag = 1 then
      if (h+1,r) ∈ ports then some tail else none
    else
      let q := follow bank i l u h neg r p
      if tag = 0 then
        (trees u δ i l neg ports f (h+1) r q tail).bind fun left =>
          trees u δ i l neg ports f (h+1) (r + period (h+1)) q left
      else
        if admissible u δ i l (h+1) neg r tag (u+(h+1)) q then some tail else none

private theorem bind_some {α β : Type} {p : Option α} {g : α → Option β} {y : β}
    (h : p.bind g = some y) : ∃ x, p = some x ∧ g x = some y := by
  cases p with
  | none => contradiction
  | some z => exact ⟨z,rfl,h⟩

theorem exists_address (neg : Bool) (h r : ℕ) (_hh : 1 ≤ h) :
    ∃ b, Fits h neg r b := by
  cases neg with
  | false =>
    refine ⟨3^r,?_⟩
    simp [Fits,signed]
  | true =>
    refine ⟨(2^h-1)*3^r,?_⟩
    rw [Fits,signed,ite_eq_left rfl]
    refine ⟨-(3:ℤ)^r, ?_⟩
    rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ (2 : ℕ)^h from Nat.one_le_two_pow)]
    push_cast
    ring

theorem trees_sound (hx : Ends u δ i l neg ports)
    (hh : 2 ≤ h) (hu : u + h + f ≤ 294) (hl : h + f ≤ 61)
    (hp : p = ticket (rotation i l u neg r) l (u+h))
    (hw : trees u δ i l neg ports f h r p bits = some rest) :
    Cell u δ i l (h+1) neg r := by
  induction f generalizing h r p bits rest with
  | zero =>
    rw [trees] at hw
    contradiction
  | succ f ih =>
    obtain ⟨b, hf⟩ := exists_address neg (h+1) r (by omega)
    have he := next_eq (h := h) (u := u) bank_ok hf (by omega) (by omega) i l
    rw [trees, hp] at hw
    dsimp only at hw
    split at hw
    · split at hw
      · exact hx.use (by assumption)
      contradiction
    rw [he] at hw
    split at hw
    · obtain ⟨m, hm, hm'⟩ := bind_some hw
      have hh' : 3 ≤ h + 1 := by omega
      exact Cell.split hh' (ih (by omega) (by omega) (by omega) rfl hm)
        (ih (by omega) (by omega) (by omega) (prefix_child hh' i l u r neg) hm')
    split at hw
    · exact leaf (by omega) le_rfl (by omega) (by assumption)
    contradiction

def traceTo (i l u : ℕ) (neg : Bool) (r : ℕ) (q : Ticket) : ℕ → Ticket
  | 0 => q
  | h+1 => follow bank i l u h neg r (traceTo i l u neg r q h)

theorem traceTo_eq (hp : p = warm i l u) (hu : u+h ≤ 294) (neg : Bool) (r : ℕ) :
    traceTo i l u neg r p h = ticket (rotation i l u neg r) l (u+h) := by
  induction h with
  | zero =>
    obtain ⟨b,hf⟩ := exists_address neg 3 r (by decide)
    rw [traceTo,hp]
    exact warm_eq hf (by omega) le_rfl i l
  | succ h ih =>
    obtain ⟨b,hf⟩ := exists_address neg (h+1) r (by omega)
    rw [traceTo,ih (by omega)]
    exact next_eq bank_ok hf (by omega) (by omega) i l

def run (u δ i l h : ℕ) (neg : Bool) (r f : ℕ)
    (ports : List (ℕ × ℕ)) (p : Ticket) (bits : ℕ) : Bool :=
  decide (2 ≤ h ∧ u + h + f ≤ 294 ∧ h + f ≤ 61) &&
    ((trees u δ i l neg ports f h r (traceTo i l u neg r p h) bits) == some 0)

theorem run_cell (hp : p = warm i l u) (hx : Ends u δ i l neg ports)
    (hw : run u δ i l h neg r f ports p bits = true) :
    Cell u δ i l (h+1) neg r := by
  simp only [run, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  exact trees_sound hx hw.1.1 hw.1.2.1 hw.1.2.2 (traceTo_eq hp (by omega) neg r) hw.2

end CollatzLocal.Narrow.TwinClaim
end
