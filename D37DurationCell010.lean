module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 196830 197559 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 197559 198288 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 198288 199017 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 199017 199746 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 199746 200475 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 200475 201204 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 201204 201933 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 201933 202662 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 202662 203391 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 203391 204120 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 204120 204849 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 204849 205578 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 205578 206307 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 206307 207036 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 207036 207765 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 207765 208494 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 208494 209223 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 209223 209952 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 209952 210681 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 210681 211410 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 211410 212139 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 212139 212868 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 212868 213597 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 213597 214326 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 214326 215055 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 215055 215784 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 215784 216513 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell10 : Verified table 196830 216513 :=
  (Verified.add (Verified.add (Verified.add (Verified.add u0
  (Verified.add u1
  u2))
  (Verified.add u3
  (Verified.add u4
  u5)))
  (Verified.add (Verified.add u6
  (Verified.add u7
  u8))
  (Verified.add (Verified.add u9
  u10)
  (Verified.add u11
  u12))))
  (Verified.add (Verified.add (Verified.add u13
  (Verified.add u14
  u15))
  (Verified.add (Verified.add u16
  u17)
  (Verified.add u18
  u19)))
  (Verified.add (Verified.add u20
  (Verified.add u21
  u22))
  (Verified.add (Verified.add u23
  u24)
  (Verified.add u25
  u26)))))
#print axioms cell10
end CollatzLocal.DurCheck
end
