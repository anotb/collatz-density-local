module

public import Level.Count.Estimate.TwinClaimShare

/-!
# Several dyadic subtrees at one angle

Each test is a signed dyadic prefix with a list of exceptions. An exception
can be proved on narrower angular intervals or by a separate dyadic check.
Only the listed prefixes are discharged by a group.
-/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

structure Branch where
  h : ℕ
  neg : Bool
  r : ℕ
  ports : List (ℕ × ℕ)
  bits : ℕ

def verify (u δ i l : ℕ) (p : Ticket) : List Branch → Bool
  | [] => true
  | a :: xs =>
    run u δ i l a.h a.neg a.r (59 - a.h) a.ports p a.bits && verify u δ i l p xs

def postponed (u δ i l : ℕ) : List Branch → Prop
  | [] => True
  | a :: xs => Ends u δ i l a.neg a.ports ∧ postponed u δ i l xs

def proved (u δ i l : ℕ) : List Branch → Prop
  | [] => True
  | a :: xs => Cell u δ i l (a.h + 1) a.neg a.r ∧ proved u δ i l xs

variable {u δ i l : ℕ} {p : Ticket} {xs : List Branch}

theorem verify_sound (hp : p = warm i l u) (he : verify u δ i l p xs = true)
    (hx : postponed u δ i l xs) : proved u δ i l xs := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih =>
    rw [verify, Bool.and_eq_true] at he
    rw [postponed] at hx
    rw [proved]
    exact ⟨run_cell hp hx.1 he.1, ih he.2 hx.2⟩

end CollatzLocal.Narrow.TwinClaim
end
