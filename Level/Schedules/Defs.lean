module

public import Level.Growth.Band

/-!
# Finite price schedule at ternary precision 99652

The two parts use identical price tests. The first lowers the
deficit of the reachable set, and the second increases the deficit
of its complement. Deficits use units of 1/1000. A row records
both endpoints, the incoming precision and total cost, the number
of repetitions, the binary width, and the four price parameters.
Only integer operations enter the verification.
-/

@[expose] public section
namespace FourRoute.Wide.Warm

/-- Transfer through a band. The flag is true for a rising deficit. -/
def Step (rising : Bool) (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ {a b n e k m R L Z G : ℕ}, PriceBand a b n k m R L Z G →
    P n e (if rising then a else b) →
    P (n + 10 * k) (e + k * (m + 92)) (if rising then b else a)

structure Record where
  a : ℕ
  b : ℕ
  n : ℕ
  e : ℕ
  k : ℕ
  m : ℕ
  R : ℕ
  L : ℕ
  Z : ℕ
  G : ℕ

def verify (rise : Bool) (u v w : ℕ) :
    List Record → ℕ → ℕ → ℕ → Bool
  | [], n, e, d => decide (n = u ∧ e = v ∧ d = w)
  | r :: rs, n, e, d =>
    decide (n = r.n ∧ e = r.e ∧ d = (if rise then r.a else r.b)) &&
    decide (PriceBand r.a r.b r.n r.k r.m r.R r.L r.Z r.G) &&
    verify rise u v w rs (r.n + 10 * r.k) (r.e + r.k * (r.m + 92))
      (if rise then r.b else r.a)

theorem sound {rise : Bool} {P : ℕ → ℕ → ℕ → Prop}
    (hstep : Step rise P) {rs : List Record} {n e d u v w : ℕ}
    (h : verify rise u v w rs n e d = true) (hp : P n e d) : P u v w := by
  induction rs generalizing n e d with
  | nil =>
    obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true
      (show decide (n = u ∧ e = v ∧ d = w) = true from h)
    exact hp
  | cons r rs ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl, rfl⟩, hprice⟩, hcheck⟩ := h
    exact ih hcheck (hstep hprice hp)

end FourRoute.Wide.Warm
end
