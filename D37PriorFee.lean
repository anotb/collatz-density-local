module
public import D37PriorBooks

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Prior.Bank

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def ppmR0 : Nat := 0x295e52876a26ff625c2323ab321f101f0b11ca3718a2f1550a0fff50c12f05d280115d319ad3175f313fd30ed3306372f3e62e7ac2d7bb2cf9c2c2782b7a32a5b5296b527e7a26a18247ca22b621fbf21d47d1a2aa17bd613b7b1067c0b09406bf700559313c23112730d55307812fdc72e9122dabe2c5702b4b52998c2831326842255482357f21ab11ef221ca4018fd716d87134ab105c60b98e07c4201e0d
def ppmR1 : Nat := 0x2edde2ecfb2ebaf2e9b52e66a2df842dadf2d3d12ce382c52a2bdb62b1632a717

def ppmRAt (i : Nat) : Nat :=
  if i < 1 then
    ppmR0
  else
    ppmR1

def ppm (i : Nat) := (ppmRAt (i/64) >>> (20*(i%64))) % 1048576


def credit (i : Nat) := 995250 * ppm i / 1000000

def fee (i : Nat) : Bool :=
  decide (37 ≤ qOf i) && decide (qOf i ≤ 1560) &&
  decide (wOf i ≤ 8192) && decide (credit i ≤ 1000000) &&
  decide ((1000000 - credit i)^65536 * 2^(seedOf i) ≤ 1000000^65536)

theorem fees : scan fee 0 77 = true := by decide +kernel

theorem fee_spec {i : Nat} (hi : i < 77) :
    37 ≤ qOf i ∧ qOf i ≤ 1560 ∧ wOf i ≤ 8192 ∧ credit i ≤ 1000000 ∧
    (1000000 - credit i)^65536 * 2^(seedOf i) ≤ 1000000^65536 := by
  have h : fee i = true := scan_at fees (Nat.zero_le _) hi
  simp only [fee,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

#print axioms fees
#print axioms fee_spec

end CollatzLocal.Narrow.DensityRoute.Port.Prior.Bank
end
