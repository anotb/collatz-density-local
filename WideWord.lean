module
public meta import WideSpeed

open Lean Elab Term

namespace CollatzLocal.Narrow.RangePlus.Wide

public meta initialize qbinary : IO.Ref (String × ByteArray) ← IO.mkRef ("", ByteArray.empty)

elab "qpacket% " file:str " at " off:num " width " len:num : term => do
  let (name,buf) ← qbinary.get
  let file := file.getString
  let (i,n) := (off.getNat,len.getNat)
  let b ← if name == file then pure buf else do
    let data ← IO.FS.readBinFile (((System.FilePath.mk (← Lean.getFileName)).parent.getD ".") / ".lake" / "build" / "tables" / file)
    qbinary.set (file,data)
    pure data
  unless n>0 && n%8 == 0 && i+n ≤ b.size do throwError "short packet"
  pure (mkNatLit (words b i (n/8)))

public def wordbits : Nat := 64
#print axioms wordbits
end CollatzLocal.Narrow.RangePlus.Wide


