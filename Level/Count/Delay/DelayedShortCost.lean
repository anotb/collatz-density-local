module

public import Level.Count.Delay.DelayedShortDefs

/-!
# Integer costs for the short interpolation

Only the last five depth quotients cost more than 1.0695.  When
a small angle forces extra depth we use it before applying the price.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Short
open ArcInteger
open Five.Baby (checkTo)

def K : ℕ := 2 ^ 30

def depth (u q : ℕ) := min 46 (max 41 ((200 * (u + q) + 316) / 317))

def fare (d j : ℕ) : ℕ :=
  if d = 92 then K * 10185 ^ j / 10000 ^ j + 1 else
  let high := min 5 (j + 6 - d)
  (K * 10695 ^ (j - high) * 12460 ^ high) / 10000 ^ j + 1

def test (d n : ℕ) (r : ℕ → State) : Bool :=
  decide (1000 * tally (fun j => (radius (r j) + (r j).err) * fare d j) (n + 1) ≤ 999 * D * K)

/-- Reflect the unsigned child across half of the incoming left entry. -/
def reflect (a b : State) : State :=
  ⟨⟨a.lo.x - b.lo.x, a.lo.y - b.lo.y⟩, ⟨a.hi.x - b.hi.x, a.hi.y - b.hi.y⟩, b.err⟩

def mirror (i l u j : ℕ) : State :=
  reflect (if j ≤ u then Short.prefix i l u j else zero) (Short.prefix i l (u + 1) j)

def signed (i l q u : ℕ) : Bool := test (depth u q) (u + 1) (mirror i l u)

def signedTo (i l q n : ℕ) : Bool := checkTo (fun k => signed i l q (k + 1)) n

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000 in
-- Compare all 372 short-depth prices in one finite calculation.
theorem prices :
    ∀ i < 6, ∀ j < 62, PacketPrice (max (41 + i) (j + 1)) j K (fare (41 + i) j) := by
  decide +kernel

theorem late_prices :
    ∀ j < 17, PacketPrice 92 j K (fare 92 j) := by decide +kernel

end CollatzLocal.Narrow.Delayed.Short
end
