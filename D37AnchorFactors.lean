module
public import D37AnchorRaw
public import Level.Five.GateNarrowSelectDelay
public import Level.Five.GateNarrowArcCombined
public import Level.Five.GateNarrowPowerMixed

/-! The unmarked, marked and delayed prices in units of 10^(-10). -/
@[expose] public section
namespace CollatzLocal.Narrow.Anchor
open _root_.CollatzLocal.AnchorRaw
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 12000

def goodEarly (a b k s : ℕ) : Prop :=
  S * earlyDen k (min s 145) ≤ basic s * earlyNum a b k (min s 145)
instance (a b k s : ℕ) : Decidable (goodEarly a b k s) := by unfold goodEarly; infer_instance

theorem basic_ledger : ∀ s < 801,
    S * 2^96 ≤ basic s * selectLow s ∨
    goodEarly 10840 10450 122 s ∨ goodEarly 10815 10400 145 s ∨ goodEarly 10790 10320 190 s :=
  by decide +kernel

theorem marked_ledger : ∀ s < 801, S * arcMarked s ≤ marked s * 2^96 :=
  by decide +kernel

def lineTest (k : ℕ) : Prop := ∀ s < 526, k < s →
    basic k ≤ slot (slow k) s ∨
    basic k * (delayLine (delayIndex k)).price s * 2^64 ≤ slot (slow k) s * selectLow (s+9)

instance (k : ℕ) : Decidable (lineTest k) := by unfold lineTest; infer_instance
theorem delay0 : lineTest 0 := by decide +kernel
theorem delay1 : lineTest 1 := by decide +kernel
theorem delay2 : lineTest 2 := by decide +kernel
theorem delay3 : lineTest 3 := by decide +kernel
theorem delay4 : lineTest 4 := by decide +kernel
theorem delay5 : lineTest 5 := by decide +kernel
theorem delay6 : lineTest 6 := by decide +kernel
theorem delay7 : lineTest 7 := by decide +kernel
theorem delay8 : lineTest 8 := by decide +kernel
theorem delay9 : lineTest 9 := by decide +kernel
theorem delay10 : lineTest 10 := by decide +kernel
theorem delay11 : lineTest 11 := by decide +kernel
theorem delay12 : lineTest 12 := by decide +kernel
theorem delay13 : lineTest 13 := by decide +kernel
theorem delay14 : lineTest 14 := by decide +kernel
theorem delay15 : lineTest 15 := by decide +kernel
theorem delay16 : lineTest 16 := by decide +kernel
theorem delay17 : lineTest 17 := by decide +kernel
theorem delay18 : lineTest 18 := by decide +kernel
theorem delay19 : lineTest 19 := by decide +kernel
theorem delay20 : lineTest 20 := by decide +kernel
theorem delay21 : lineTest 21 := by decide +kernel
theorem delay22 : lineTest 22 := by decide +kernel
theorem delay23 : lineTest 23 := by decide +kernel
theorem delay24 : lineTest 24 := by decide +kernel
theorem delay25 : lineTest 25 := by decide +kernel
theorem delay26 : lineTest 26 := by decide +kernel
theorem delay27 : lineTest 27 := by decide +kernel
theorem delay28 : lineTest 28 := by decide +kernel
theorem delay29 : lineTest 29 := by decide +kernel
theorem delay30 : lineTest 30 := by decide +kernel
theorem delay31 : lineTest 31 := by decide +kernel
theorem delay32 : lineTest 32 := by decide +kernel
theorem delay33 : lineTest 33 := by decide +kernel
theorem delay34 : lineTest 34 := by decide +kernel
theorem delay35 : lineTest 35 := by decide +kernel
theorem delay36 : lineTest 36 := by decide +kernel
theorem delay37 : lineTest 37 := by decide +kernel
theorem delay38 : lineTest 38 := by decide +kernel
theorem delay39 : lineTest 39 := by decide +kernel
theorem delay40 : lineTest 40 := by decide +kernel
theorem delay41 : lineTest 41 := by decide +kernel
theorem delay42 : lineTest 42 := by decide +kernel
theorem delay43 : lineTest 43 := by decide +kernel
theorem delay44 : lineTest 44 := by decide +kernel
theorem delay45 : lineTest 45 := by decide +kernel
theorem delay46 : lineTest 46 := by decide +kernel
theorem delay47 : lineTest 47 := by decide +kernel
theorem delay48 : lineTest 48 := by decide +kernel
theorem delay49 : lineTest 49 := by decide +kernel
theorem delay50 : lineTest 50 := by decide +kernel
theorem delay51 : lineTest 51 := by decide +kernel
theorem delay52 : lineTest 52 := by decide +kernel
theorem delay53 : lineTest 53 := by decide +kernel
theorem delay54 : lineTest 54 := by decide +kernel
theorem delay55 : lineTest 55 := by decide +kernel
theorem delay56 : lineTest 56 := by decide +kernel
theorem delay57 : lineTest 57 := by decide +kernel
theorem delay58 : lineTest 58 := by decide +kernel
theorem delay59 : lineTest 59 := by decide +kernel
theorem delay60 : lineTest 60 := by decide +kernel
theorem delay61 : lineTest 61 := by decide +kernel
theorem delay62 : lineTest 62 := by decide +kernel
theorem delay63 : lineTest 63 := by decide +kernel
theorem delay64 : lineTest 64 := by decide +kernel
theorem delay65 : lineTest 65 := by decide +kernel
theorem delay66 : lineTest 66 := by decide +kernel
theorem delay67 : lineTest 67 := by decide +kernel
theorem delay68 : lineTest 68 := by decide +kernel
theorem delay69 : lineTest 69 := by decide +kernel
theorem delay70 : lineTest 70 := by decide +kernel
theorem delay71 : lineTest 71 := by decide +kernel
theorem delay72 : lineTest 72 := by decide +kernel
theorem delay73 : lineTest 73 := by decide +kernel
theorem delay74 : lineTest 74 := by decide +kernel
theorem delay75 : lineTest 75 := by decide +kernel
theorem delay76 : lineTest 76 := by decide +kernel
theorem delay77 : lineTest 77 := by decide +kernel
theorem delay78 : lineTest 78 := by decide +kernel
theorem delay79 : lineTest 79 := by decide +kernel
theorem delay80 : lineTest 80 := by decide +kernel

theorem delay_ledger {k : ℕ} (hk : k ≤ 80) : lineTest k := by
  interval_cases k
  · exact delay0
  · exact delay1
  · exact delay2
  · exact delay3
  · exact delay4
  · exact delay5
  · exact delay6
  · exact delay7
  · exact delay8
  · exact delay9
  · exact delay10
  · exact delay11
  · exact delay12
  · exact delay13
  · exact delay14
  · exact delay15
  · exact delay16
  · exact delay17
  · exact delay18
  · exact delay19
  · exact delay20
  · exact delay21
  · exact delay22
  · exact delay23
  · exact delay24
  · exact delay25
  · exact delay26
  · exact delay27
  · exact delay28
  · exact delay29
  · exact delay30
  · exact delay31
  · exact delay32
  · exact delay33
  · exact delay34
  · exact delay35
  · exact delay36
  · exact delay37
  · exact delay38
  · exact delay39
  · exact delay40
  · exact delay41
  · exact delay42
  · exact delay43
  · exact delay44
  · exact delay45
  · exact delay46
  · exact delay47
  · exact delay48
  · exact delay49
  · exact delay50
  · exact delay51
  · exact delay52
  · exact delay53
  · exact delay54
  · exact delay55
  · exact delay56
  · exact delay57
  · exact delay58
  · exact delay59
  · exact delay60
  · exact delay61
  · exact delay62
  · exact delay63
  · exact delay64
  · exact delay65
  · exact delay66
  · exact delay67
  · exact delay68
  · exact delay69
  · exact delay70
  · exact delay71
  · exact delay72
  · exact delay73
  · exact delay74
  · exact delay75
  · exact delay76
  · exact delay77
  · exact delay78
  · exact delay79
  · exact delay80

#print axioms basic_ledger
#print axioms marked_ledger
#print axioms delay_ledger
end CollatzLocal.Narrow.Anchor
end
