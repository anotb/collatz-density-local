module

public import Level.Count.Header.HeaderCheck

/-!
# Packed interval witnesses

The digits of each record, starting from its least significant digit,
are the length of the interval and then the exponents in decreasing
order. The decoder makes no correctness assumptions about these digits.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header

def decodePositions (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | r+1, x => x % B :: decodePositions B r (x / B)

def decode (B r : ℕ) : ℕ → ℕ → List (ℕ × List ℕ)
  | 0, _ => []
  | t+1, x =>
    (x % B, decodePositions B r (x / B)) :: decode B r t (x / B ^ (r + 1))

theorem packed {D r p q x n : ℕ} (B t u : ℕ)
    (h : check D r p q x n (decode B r t u) = true) :
    Segment D r p q x n :=
  verify _ h

private theorem smallCycle : Segment 450 2 9 0 1 13122 :=
  packed 512 43 0x354d46004f6660489d743428a40041964082849f1a5b0ea39b71ccc67c3284e6cab124c95e3724a609b574504a6cab105dcd42b2c224311e618fb384527588fe502aa309d7b3300666ae00cf946072326c2b1e618525ab405c9d741093ae8cb683c8ecaa8c01c6d8c56b11fc0418648e0b089164b56849b41e42e18648589c93018499e0f1fa88925e418fed6760d8a570 (by decide +kernel)

theorem nine : Full 450 2 9 :=
  Segment.full (p := 8) smallCycle

end CollatzLocal.Fold.Header
end
