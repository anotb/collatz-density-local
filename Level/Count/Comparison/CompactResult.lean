module

public import Level.Count.Comparison.CompactMore
public import Level.Count.Comparison.CompactClass
public import Level.Count.Comparison.CompactShortA
public import Level.Count.Comparison.CompactShortB
public import Level.Count.Comparison.CompactShortC
public import Level.Count.Comparison.CompactShortD
public import Level.Count.Comparison.CompactShortE

/-!
# Twelve marked positions giving twenty-seven trits

The five-mark word fixes the first fourteen trits.  The seven-mark word
writes the next thirteen while keeping its first nine trits fixed.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Compact
open CollatzLocal.Fold Lane

theorem writes150 : Header.Writes 150 7 9 13 1 := by
  have h : Cover 150 7 9 0 (3 ^ 13) :=
    (blockShortA.join blockShortB).join ((blockShortC.join blockShortD).join blockShortE)
  exact h.writes

theorem full241 : Header.Full 241 12 27 :=
  Header.combine (R := 5) (k := 9) (h := 13) (g := 7) (D := 91) (d := 150)
    (by decide) full91 writes150

end CollatzLocal.Narrow.Compact
end
