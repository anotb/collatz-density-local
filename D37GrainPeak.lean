module
public import WideDeep
public import D37GrainFour
public import CutProof

/-! Use a variable number of steps at the entrance to the same 18-trit table. -/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide.Deep
open Five CollatzLocal.Narrow.RangePlus.Close

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000

theorem available : Proof rate 4210773 := by
  obtain ⟨w,hi,hr,lo⟩ := Start18.support_at_input
  exact Prune.offer hi hr lo checked

theorem plan : Close.Sharp rate 4210773 230 :=
  ⟨available,Four.price_point,by decide⟩

theorem price : charge 115 127 230 ≤ baseCost 115 127 4210773 * 2^1143 := by decide +kernel

theorem power (N : ℕ) (h : 6 ≤ N) :
    N^115 ≤ 2^1143 * (clockBand N).card^127 := plan.power price N h

theorem count {h k : ℕ} (hl : 3 ≤ h) (hk : 1143+127*k ≤ 115*h) :
    2^k ≤ (clockBand (2^h)).card := by
  apply (Nat.pow_le_pow_iff_left (by decide : (127 : ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 1143)
  refine le_trans ?_ (power (2^h)
    ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) hl)))
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem finite_bound {N B P : ℕ} (hn : N ≤ 2^B)
    (hb : 1143+B*12 ≤ 127*P) : ⌊(1/2^P : ℚ)*N⌋₊ ≤ (clockBand N).card :=
  plan.finite_bound (k:=12) (by decide) (by decide) (by omega) hb price hn

theorem finite_k4 (N : ℕ) (h : N ≤ 2^693494) :
    ⌊(1/2^(65536 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card := finite_bound h (by decide)

theorem finite_k3 (N : ℕ) (h : N ≤ 2^2614) :
    ⌊(1/2^(256 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card := finite_bound h (by decide)

theorem larger_k4 (N : ℕ) (h : 10000000*N ≤ 11217299*2^693494) :
    ⌊(1/2^(65536 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card :=
  plan.scaled (k:=12) (C:=1144) (v:=10000000) (z:=11217299) (B:=693494)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h

theorem larger_k3 (N : ℕ) (h : 10000000*N ≤ 11217299*2^2614) :
    ⌊(1/2^(256 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card :=
  plan.scaled (k:=12) (C:=1144) (v:=10000000) (z:=11217299) (B:=2614)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h

theorem larger_128 (N : ℕ) (h : 10000000*N ≤ 14132912*2^1259) :
    ⌊(1/2^(128 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card :=
  plan.scaled (k:=12) (C:=1148) (v:=10000000) (z:=14132912) (B:=1259)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h

theorem of_mass {b : ℕ} {A : Finset ℕ} {t : ℕ → ℕ} (hs : Renew.Routes b A t)
    (hb : b ≤ 552494) (hp : 5 ≤ 6*(2^65416 : ℚ)*Renew.mass A t) :
    Renew.AllCutoffs :=
  plan.of_mass (k:=12) (B:=693494) (C:=1143) (by decide) (by decide)
    (by decide) price hs (by omega) hp

#print axioms available
#print axioms plan
#print axioms price
#print axioms power
#print axioms count
#print axioms finite_bound
#print axioms finite_k4
#print axioms finite_k3
#print axioms larger_k4
#print axioms larger_k3
#print axioms larger_128
#print axioms of_mass
end CollatzLocal.Narrow.RangePlus.Wide.Deep
end
