module

public import Level.Count.Tree.TreeNewBits
public import Level.Count.Data.TreeNewDataA
public import Level.Count.Data.TreeNewDataB
public import Level.Count.Data.TreeNewDataC
public import Level.Count.Data.TreeNewDataD
public import Level.Count.Data.TreeNewDataE
public import Level.Count.Data.TreeNewDataF
public import Level.Count.Data.TreeNewDataG
public import Level.Count.Data.TreeNewDataH
public import Level.Count.Data.TreeNewDataI

/-! Decoding the local packet table before checking its rows. -/

@[expose] public section
namespace CollatzLocal.Narrow.NewPack

open CollatzLocal.Batch CollatzLocal.Narrow.Pack

def fieldTable (i : Nat) : Nat :=
  (if i < 2916 then (if i < 1458 then (if i < 729 then bitsA i else bitsB i) else (if i < 2187 then bitsC i else bitsD i)) else (if i < 4374 then (if i < 3645 then bitsE i else bitsF i) else (if i < 5103 then bitsG i else (if i < 5832 then bitsH i else bitsI i))))

def packedValues : Nat → Nat := source 6561 6561 13 (fun i => decode 6561 (fieldTable i))

def rowTest : Nat → Bool := check 6561 6561 13 4 packedValues

theorem tip_test : 134217727 ≤ 61 * (clean 6561 (packedValues 1) % base) := by
  decide +kernel

end CollatzLocal.Narrow.NewPack
end
