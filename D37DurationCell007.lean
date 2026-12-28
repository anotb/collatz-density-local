module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 137781 138510 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 138510 139239 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 139239 139968 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 139968 140697 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 140697 141426 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 141426 142155 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 142155 142884 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 142884 143613 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 143613 144342 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 144342 145071 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 145071 145800 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 145800 146529 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 146529 147258 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 147258 147987 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 147987 148716 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 148716 149445 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 149445 150174 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 150174 150903 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 150903 151632 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 151632 152361 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 152361 153090 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 153090 153819 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 153819 154548 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 154548 155277 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 155277 156006 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 156006 156735 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 156735 157464 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell7 : Verified table 137781 157464 :=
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
#print axioms cell7
end CollatzLocal.DurCheck
end
