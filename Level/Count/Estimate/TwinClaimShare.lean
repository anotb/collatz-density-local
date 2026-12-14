module

public import Level.Count.Estimate.TwinClaimWalk

/-!
# Sharing a common angular prefix

For one fixed angle the four initial classes and their descendants use
the same first u rows. A saved prefix is checked against those rows in
all four coordinates before any descendant can use it.
-/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

variable {u i l δ f a b c d : ℕ} {p q : Ticket}

def equalTicket (p q : Ticket) : Bool :=
  (p.buf.p.x == q.buf.p.x) && (p.buf.p.y == q.buf.p.y) &&
  (p.buf.m == q.buf.m) && (p.debt == q.debt)

theorem equalTicket_sound (he : equalTicket p q = true) : p = q := by
  obtain ⟨⟨⟨x, y⟩, m⟩, w⟩ := p
  obtain ⟨⟨⟨x', y'⟩, m'⟩, w'⟩ := q
  simp only [equalTicket, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := he
  rfl

def four (u δ i l f : ℕ) (p : Ticket) (a b c d : ℕ) : Bool :=
  run u δ i l 2 false 0 f [] p a && run u δ i l 2 false 1 f [] p b &&
  run u δ i l 2 true 0 f [] p c && run u δ i l 2 true 1 f [] p d

theorem four_sound (hp : p = warm i l u) (e : four u δ i l f p a b c d = true) :
    Sector u δ i l := by
  simp only [four, Bool.and_eq_true] at e
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := e
  exact roots (run_cell (ports := []) hp True.intro ha) (run_cell (ports := []) hp True.intro hb)
    (run_cell (ports := []) hp True.intro hc) (run_cell (ports := []) hp True.intro hd)

end CollatzLocal.Narrow.TwinClaim
end
