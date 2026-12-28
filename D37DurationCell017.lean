module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 334611 335340 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 335340 336069 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 336069 336798 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 336798 337527 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 337527 338256 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 338256 338985 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 338985 339714 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 339714 340443 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 340443 341172 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 341172 341901 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 341901 342630 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 342630 343359 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 343359 344088 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 344088 344817 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 344817 345546 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 345546 346275 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 346275 347004 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 347004 347733 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 347733 348462 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 348462 349191 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 349191 349920 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 349920 350649 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 350649 351378 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 351378 352107 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 352107 352836 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 352836 353565 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 353565 354294 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell17 : Verified table 334611 354294 :=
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
#print axioms cell17
end CollatzLocal.DurCheck
end
