module
public import D37CarryMask0
public import D37CarryMask1
public import D37CarryMask2
public import D37CarryMask3
public import D37CarryMask4
public import D37CarryMask5
public import D37CarryMask6
public import D37CarryFee

@[expose] public section
namespace CollatzLocal.CarryCheck
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def classes : List (Nat × Nat) := [(4601,bits4601),
    (5101,bits5101),
    (5601,bits5601),
    (6101,bits6101),
    (6601,bits6601),
    (7101,bits7101),
    (7601,bits7601),
    (8101,bits8101),
    (8601,bits8601),
    (9101,bits9101),
    (9601,bits9601),
    (10101,bits10101),
    (10601,bits10601),
    (11101,bits11101),
    (11601,bits11601),
    (12101,bits12101),
    (12601,bits12601),
    (13101,bits13101),
    (13601,bits13601),
    (14101,bits14101),
    (14601,bits14601),
    (15101,bits15101),
    (15601,bits15601),
    (16101,bits16101),
    (16601,bits16601),
    (17101,bits17101),
    (18101,bits18101),
    (18601,bits18601),
    (20101,bits20101),
    (29101,bits29101),
    (30601,bits30601)]
theorem paid : Screened classes :=
  (Screened.cons good4601 (Screened.cons good5101 (Screened.cons good5601 (Screened.cons good6101 (Screened.cons good6601 (Screened.cons good7101 (Screened.cons good7601 (Screened.cons good8101 (Screened.cons good8601 (Screened.cons good9101 (Screened.cons good9601 (Screened.cons good10101 (Screened.cons good10601 (Screened.cons good11101 (Screened.cons good11601 (Screened.cons good12101 (Screened.cons good12601 (Screened.cons good13101 (Screened.cons good13601 (Screened.cons good14101 (Screened.cons good14601 (Screened.cons good15101 (Screened.cons good15601 (Screened.cons good16101 (Screened.cons good16601 (Screened.cons good17101 (Screened.cons good18101 (Screened.cons good18601 (Screened.cons good20101 (Screened.cons good29101 (Screened.cons good30601 Screened.nil)))))))))))))))))))))))))))))))
private theorem pp0 : FeeTest fee classes 0 729 := FeeTest.piece (n:=729) (by decide +kernel)
private theorem pp1 : FeeTest fee classes 729 1458 := FeeTest.piece (n:=729) (by decide +kernel)
private theorem pp2 : FeeTest fee classes 1458 2187 := FeeTest.piece (n:=729) (by decide +kernel)
private theorem pp3 : FeeTest fee classes 2187 2916 := FeeTest.piece (n:=729) (by decide +kernel)
private theorem pp4 : FeeTest fee classes 2916 3645 := FeeTest.piece (n:=729) (by decide +kernel)
private theorem pp5 : FeeTest fee classes 3645 4374 := FeeTest.piece (n:=729) (by decide +kernel)
private theorem pp6 : FeeTest fee classes 4374 5103 := FeeTest.piece (n:=729) (by decide +kernel)
private theorem pp7 : FeeTest fee classes 5103 5832 := FeeTest.piece (n:=729) (by decide +kernel)
private theorem pp8 : FeeTest fee classes 5832 6561 := FeeTest.piece (n:=729) (by decide +kernel)
theorem fees : FeeTest fee classes 0 6561 :=
  (FeeTest.add (FeeTest.add (FeeTest.add pp0
    pp1)
    (FeeTest.add pp2
    pp3))
    (FeeTest.add (FeeTest.add pp4
    pp5)
    (FeeTest.add pp6
    (FeeTest.add pp7
    pp8))))

#print axioms fees
end CollatzLocal.CarryCheck
end
