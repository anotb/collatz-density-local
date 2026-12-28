module
public import D37DurationCell000
public import D37DurationCell001
public import D37DurationCell002
public import D37DurationCell003
public import D37DurationCell004
public import D37DurationCell005
public import D37DurationCell006
public import D37DurationCell007
public import D37DurationCell008
public import D37DurationCell009
public import D37DurationCell010
public import D37DurationCell011
public import D37DurationCell012
public import D37DurationCell013
public import D37DurationCell014
public import D37DurationCell015
public import D37DurationCell016
public import D37DurationCell017
public import D37DurationCell018
public import D37DurationCell019
public import D37DurationCell020
public import D37DurationCell021
public import D37DurationCell022
public import D37DurationCell023
public import D37DurationCell024
public import D37DurationCell025
public import D37DurationCell026

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem allRows : Verified table 0 531441 :=
  (Verified.add (Verified.add (Verified.add (Verified.add cell0
  (Verified.add cell1
  cell2))
  (Verified.add cell3
  (Verified.add cell4
  cell5)))
  (Verified.add (Verified.add cell6
  (Verified.add cell7
  cell8))
  (Verified.add (Verified.add cell9
  cell10)
  (Verified.add cell11
  cell12))))
  (Verified.add (Verified.add (Verified.add cell13
  (Verified.add cell14
  cell15))
  (Verified.add (Verified.add cell16
  cell17)
  (Verified.add cell18
  cell19)))
  (Verified.add (Verified.add cell20
  (Verified.add cell21
  cell22))
  (Verified.add (Verified.add cell23
  cell24)
  (Verified.add cell25
  cell26)))))
#print axioms allRows
end CollatzLocal.DurCheck
end
