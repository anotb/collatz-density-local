module
public import ExactStep
public import WideRate
public import WideW00
public import WideW01
public import WideW02
public import WideW03
public import WideW04
public import WideW05
public import WideW06
public import WideW07
public import WideW08
public import WideW09
import all WideD0009
import all WideD0010
import all WideD0011
import all WideD0109
import all WideD0110
import all WideD0111
import all WideD0209
import all WideD0210
import all WideD0211
import all WideD0309
import all WideD0310
import all WideD0311
import all WideD0409
import all WideD0410
import all WideD0411
import all WideD0509
import all WideD0510
import all WideD0511
import all WideD0609
import all WideD0610
import all WideD0611
import all WideD0709
import all WideD0710
import all WideD0711
import all WideD0809
import all WideD0810
import all WideD0811
import all WideD0909
import all WideD0910
import all WideD0911

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide.Start18
open CollatzLocal.Narrow.RangePlus.Improve
set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

noncomputable def lowAt (c : Nat) : Nat → Nat :=
  (if c < 5 then (if c < 2 then (if c < 1 then low0 else low1) else (if c < 3 then low2 else (if c < 4 then low3 else low4))) else (if c < 7 then (if c < 6 then low5 else low6) else (if c < 8 then low7 else (if c < 9 then low8 else low9))))

noncomputable def input (c : Nat) := field 19683 6561 (lowAt c)

theorem checked : 2926652 ≤ Close.pricesAfter rate input 18 1 5 := by
  decide +kernel

#print axioms checked
end CollatzLocal.Narrow.RangePlus.Wide.Start18
end
