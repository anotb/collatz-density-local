module

public import DensityHead

/-!
# The first eighteen conductor bands

The initial diagonal is taken at 512 binary letters. Further cuts
take ten bits off the usual upward-rounded binary depth. The exact
diagonal price in the moment estimate allows these shorter heads.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Density

open Relax.Paid

def shortCut : ℕ → ℕ
  | 0 => 0
  | 1 => 320
  | 2 => 332
  | 3 => 344
  | 4 => 356
  | 5 => 374
  | 6 => 392
  | 7 => 410
  | 8 => 445
  | 9 => 480
  | 10 => 515
  | 11 => 570
  | 12 => 625
  | 13 => 705
  | 14 => 785
  | 15 => 865
  | 16 => 975
  | 17 => 1085
  | _ => 1200

def shortBits (i : ℕ) := if i = 1 then 512 else (317 * shortCut i + 199) / 200 - 10

def shortCost (i : ℕ) :=
  let H := shortBits (i+1)
  energy 36 H (shortCut i) (shortCut (i+1)) 0 H ^ 2

def shortTotal : ℕ → ℕ
  | 0 => 0
  | i+1 => shortTotal i + shortCost i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem short_verified : shortTotal 18 ≤ 7980 * 2^120 := by decide +kernel

#print axioms short_verified

end CollatzLocal.Narrow.Fourth.Density
end
