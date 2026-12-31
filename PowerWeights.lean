module

public import PowerKernel
public import PowerData0
public import PowerData1
public import PowerData2
public import PowerData3
public import PowerData4
public import PowerData5
public import PowerData6
public import PowerData7
public import PowerData8
public import PowerData9
public import PowerData10
public import PowerData11
public import PowerData12
public import PowerData13

/-! Dispatching the credit and splitting each packed word. -/

@[expose] public section
namespace CollatzLocal.Narrow.Rise

open Pack CollatzLocal.Batch

def packet (c j : Nat) : Nat :=
  let v := (if c < 7 then (if c < 3 then (if c < 1 then Chart0.atIndex j else (if c < 2 then Chart1.atIndex j else Chart2.atIndex j)) else (if c < 5 then (if c < 4 then Chart3.atIndex j else Chart4.atIndex j) else (if c < 6 then Chart5.atIndex j else Chart6.atIndex j))) else (if c < 10 then (if c < 8 then Chart7.atIndex j else (if c < 9 then Chart8.atIndex j else Chart9.atIndex j)) else (if c < 12 then (if c < 11 then Chart10.atIndex j else Chart11.atIndex j) else (if c < 13 then Chart12.atIndex j else Chart13.atIndex j))))
  v + ((v >>> 32) <<< 70016)

def check (c : Nat) := test 2187 243 12 packet c

#print axioms packet
end CollatzLocal.Narrow.Rise
end
