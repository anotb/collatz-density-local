module
public import PlusReserve
public import PlusAccess

/-!
# A timely separated population with no upper limit on h

The first stage earns a uniform saved clock. Each additional two bits
there buy a halving of reserve. The second stage uses the original
credit table at zero starting credit separately below every seed.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Stretch
open Finset CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000

variable {m n k f h j y L U H s : ℕ} {p : Prices m n}

def seeds (s : ℕ) := 30738+(8*s+2)/5

theorem timely (hy : Receiver h y) (hh : 10 ≤ h) : Third.Timely 20999 (h+2) y := by
  obtain ⟨ho,hl,hu,r,hr,hb⟩ := hy
  exact ⟨hu,h,r,hh,hl,by rw [oddPart_of_odd ho,hr],hb⟩

private theorem size {v d : ℕ} (hn : 0 < n) (hl : 0 < L) (price : U^n ≤ 2^H*L^n)
    (hv : L ≤ v) (hy : y < 2^j)
    (hg : (3*2^h)^m * v^n ≤ 1^m * U^n * (3*y+1)^m * d^n)
    (hk : H + m*j + n*k ≤ m*h) : 2^k ≤ d := by
  have hs : (2^h)^m ≤ 2^H * (2^j)^m * d^n := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℕ)^m * L^n)
    calc
      _ = (3*2^h)^m * L^n := by rw [mul_pow]; ring
      _ ≤ (3*2^h)^m * v^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
      _ ≤ 1^m * U^n * (3*y+1)^m * d^n := hg
      _ ≤ 1^m * (2^H * L^n) * (3*2^j)^m * d^n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ price)
          (Nat.pow_le_pow_left (by omega : 3*y+1 ≤ 3*2^j) m))
      _ = _ := by rw [one_pow, mul_pow]; ring
  apply (Nat.pow_le_pow_iff_left hn.ne').mp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^H * (2^j)^m)
  refine le_trans ?_ hs
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,
    Nat.mul_comm j m,Nat.mul_comm k n,Nat.mul_comm h m]
  exact Nat.pow_le_pow_right (by decide) hk


theorem expand (t : Support p f L U) (hn : 0 < n) (hc : 0 < L)
    (charge : U^n ≤ 2^H*L^n) (hl : 38435+2*s ≤ h) (hh : h ≤ 16751400+33400000*s)
    (hk : H + m*(38435+2*s) + n*k ≤ m*h) (z : ℕ) (hz : First.Seed (38433+2*s) z) :
    ∃ A, Renew.Cut (Receiver h) z A ∧ 2^k ≤ A.card := by
  obtain ⟨w,t',lo,hi⟩ := t
  obtain ⟨hy,hu,c,hr⟩ := hz
  rw [show 38433+2*s+2 = 38435+2*s by omega] at hu
  have hu' : z < 4*2^h :=
    (hu.trans_le (Nat.pow_le_pow_right (by decide) hl)).trans_le
      (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨A,ha,hg⟩ := t'.grow (path hh) (by decide) hi
    (c:=0) (y:=z) ⟨promote hr hy,hu'⟩
  exact ⟨A,ha,size hn hc charge (lo z) hu hg hk⟩

theorem all_scales (t : Support p f L U) (hn : 0 < n) (hc : 0 < L)
    (charge : U^n ≤ 2^H*L^n) (hl : 38435+2*extra h ≤ h)
    (hk : H+m*(38435+2*extra h)+n*(k-seeds (extra h)) ≤ m*h) :
    ∃ A, Renew.Cut (Receiver h) 5 A ∧ 2^k ≤ A.card := by
  obtain ⟨A,ha,hk'⟩ := First.population (h:=38433+2*extra h)
    (k:=seeds (extra h)) (by omega) (by unfold seeds; omega)
  obtain ⟨D,hd,hh'⟩ := RangePlus.extend ha (2^(k-seeds (extra h)))
    (expand t hn hc charge hl (extra_covers h) hk)
  refine ⟨D,hd,?_⟩
  calc
    _ ≤ 2^(seeds (extra h)+(k-seeds (extra h))) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^seeds (extra h)*2^(k-seeds (extra h)) := by rw [pow_add]
    _ ≤ A.card*2^(k-seeds (extra h)) := Nat.mul_le_mul_right _ hk'
    _ ≤ _ := hh'

theorem nine_all (t : Support nine 206 45774 134217727) (hl : 38448 ≤ h)
    (hk : 38651+18*extra h+10*k ≤ 9*h+10*((8*extra h+2)/5)) :
    ∃ A, Renew.Cut (Receiver h) 5 A ∧ 2^k ≤ A.card := by
  refine all_scales t (H:=116) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · unfold extra
    omega
  · unfold seeds
    unfold extra at hk ⊢
    omega

theorem nine_slope (t : Support nine 206 45774 134217727) (hl : 38448 ≤ h)
    (hk : 16700000*(38656+10*k) ≤ 150299999*h) :
    ∃ A, Renew.Cut (Receiver h) 5 A ∧ 2^k ≤ A.card := by
  apply nine_all t hl
  unfold extra
  omega

#print axioms timely
#print axioms expand
#print axioms all_scales
#print axioms nine_all
#print axioms nine_slope
end CollatzLocal.Narrow.RangePlus.Stretch
end
