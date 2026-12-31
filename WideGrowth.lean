module

public import PlusAccess
import all RenewPool

/-!
# Finite range and disjoint routing for any certified prices

This interface separates the exponent and the root charge from the large
table. It also accepts late estimates that price individual receivers at
different heights.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide
open Finset Five Rise
open Renew (Routes AllCutoffs mass)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000

variable {m n C k f P B N h j b : ℕ} {p : Prices m n} {A : Finset ℕ} {t : ℕ → ℕ}

structure Law (p : Prices m n) (f C : ℕ) : Prop where
  proof : Certificate p f
  cost : 8192^m * f^n * 16^m ≤ 2^C * 3^m

theorem Law.power (t : Law p f C) (N : ℕ) (h : 2^18 ≤ N) :
    N^m ≤ 2^C * (clockBand N).card^n := power_of_certificate t.proof t.cost N h

theorem Law.count (t : Law p f C) (hn : 0 < n) (hl : 18 ≤ h) (hk : C+n*j ≤ m*h) :
    2^j ≤ (clockBand (2^h)).card := by
  apply (Nat.pow_le_pow_iff_left hn.ne').mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos C)
  refine le_trans ?_ (t.power (2^h) (Nat.pow_le_pow_right (by decide) hl))
  rw [← pow_mul,← pow_mul,← pow_add,Nat.mul_comm j n,Nat.mul_comm h m]
  exact Nat.pow_le_pow_right (by decide) hk

theorem Law.finite_bound (t : Law p f C) (hn : 0 < n) (hs : n = m+k)
    (hp : 18 ≤ P) (hb : B*k+C ≤ n*P) (hx : N ≤ 2^B) :
    ⌊(1/2^P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply floor_of_count hp
  intro h
  have hg := t.power N h
  rw [hs] at hn hb hg
  exact Renew.interpolate (k:=k) hn hg hx hb

theorem Law.merge (t : Law p f C) (hn : 0 < n) (hs : n = m+k)
    (hp : 18 ≤ P) (hb : B*k+C ≤ n*P)
    (late : 2^B ≤ N → N ≤ 2^P * (clockBand N).card) :
    ⌊(1/2^P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  rcases le_total N (2^B) with h | h
  · exact t.finite_bound hn hs hp hb h
  exact floor_of_count hp (fun _ => late h)

theorem Law.of_mass (t' : Law p f C) (hn : 0 < n) (hs : n = m+k)
    (hb : B*k+C ≤ n*65536) (path : Routes b A t) (hr : b+141000 ≤ B)
    (price : 5 ≤ 6 * (2^65416 : ℚ) * mass A t) : AllCutoffs := by
  intro N
  apply t'.merge hn hs (by decide) hb
  intro h
  have hm := mass_bound path ((Nat.pow_le_pow_right (by decide) hr).trans h)
  exact Pool.bound (D:=0) (J:=120) (by simpa only [pow_zero,one_mul] using hm) price (by decide)

theorem Law.of_size (t' : Law p f C) (hn : 0 < n) (hs : n = m+k)
    (hb : B*k+C ≤ n*65536) (path : Routes b A t) (hr : b+141000 ≤ B)
    (hk : 2^j ≤ A.card) (hp : b ≤ 65416+j) : AllCutoffs := by
  have hw : (A.card:ℚ) ≤ 2^b * mass A t := by
    unfold mass
    rw [mul_sum]
    calc
      _ = ∑ _y ∈ A, (1 : ℚ) := by rw [sum_const,nsmul_eq_mul,mul_one]
      _ ≤ _ := by
        refine sum_le_sum fun y hy => ?_
        rw [← mul_div_assoc,mul_one,le_div_iff₀
          (by exact_mod_cast path.pos y hy : (0:ℚ)<t y),one_mul]
        exact_mod_cast (path.paid y hy).1.1.le
  have hm : 0 ≤ mass A t := by unfold mass; positivity
  apply t'.of_mass hn hs hb path hr
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^j)
  have h₁ : (2:ℚ)^j ≤ 2^b * mass A t :=
    (show (2:ℚ)^j ≤ A.card by exact_mod_cast hk).trans hw
  calc
    _ ≤ 2^j * (6:ℚ) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ ≤ 2^b * mass A t * 6 := mul_le_mul_of_nonneg_right h₁ (by norm_num)
    _ ≤ 2^(65416+j) * mass A t * 6 := by gcongr; norm_num
    _ = _ := by rw [pow_add]; ring

#print axioms Law.power
#print axioms Law.count
#print axioms Law.finite_bound
#print axioms Law.merge
#print axioms Law.of_mass
#print axioms Law.of_size
end CollatzLocal.Narrow.RangePlus.Wide
end
