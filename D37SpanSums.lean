module
public import D37SlideSums
@[expose] public section
namespace CollatzLocal.SlideRaw
open NoiseRaw
set_option maxRecDepth 20000
set_option maxHeartbeats 38000000

def later (r : Nat) := if r = 62 then 1181 else if r = 63 then 1205 else 1218
def Three (xs : List Row) : Prop :=
  ∀ r : Nat, 62 ≤ r → r < 65 → tally (later r) r (recordAt xs r) 1392 ≤ 10^9

theorem last20 : ∀ r < 65, 62 ≤ r →
    tally (later r) r (recordAt set20 r) 1392 ≤ 10^9 := by decide +kernel
theorem last21 : ∀ r < 65, 62 ≤ r →
    tally (later r) r (recordAt set21 r) 1392 ≤ 10^9 := by decide +kernel

theorem additional : Three set20 ∧ Three set21 :=
  ⟨fun r hl hr => last20 r hr hl,fun r hl hr => last21 r hr hl⟩

#print axioms additional
end CollatzLocal.SlideRaw
end
