module
public import WideGrowth

/-! Transfer the fast initial cut through any nonzero uniform entrance bound. -/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide
open Finset
open Renew (AllCutoffs)
open Renew.Fast (hits siblings hits_subset)

set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000

variable {m n C k f B h j b y L U H α β I a root : ℕ} {p : Prices m n} {A : Finset ℕ}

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
    (charge : U^n ≤ 2^H*L^n) (hl : 38435 ≤ h) (hh : h ≤ 514142)
    (hk : H + m*38435 + n*k ≤ m*h) (z : ℕ) (hz : First.Seed 38433 z) :
    ∃ A, Renew.Cut (Receiver h) z A ∧ 2^k ≤ A.card := by
  obtain ⟨w,t',lo,hi⟩ := t
  obtain ⟨hy,hu,c,hr⟩ := hz
  have hu' : z < 4*2^h :=
    (hu.trans_le (Nat.pow_le_pow_right (by decide) hl)).trans_le
      (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨A,ha,hg⟩ := t'.grow (saved_path hh) (by decide) hi
    (c:=0) (y:=z) ⟨promote hr hy,hu'⟩
  exact ⟨A,ha,size hn hc charge (lo z) hu hg hk⟩

theorem mixed (t : Support p f L U) (hn : 0 < n) (hc : 0 < L)
    (charge : U^n ≤ 2^H*L^n) (hl : 38435 ≤ h) (hh : h ≤ 514142)
    (hk : H + m*38435 + n*(k-30738) ≤ m*h) :
    ∃ A, Renew.Cut (Receiver h) 5 A ∧ 2^k ≤ A.card := by
  obtain ⟨A,ha,hk'⟩ := First.starters
  obtain ⟨D,hd,hh'⟩ := RangePlus.extend ha (2^(k-30738)) (expand t hn hc charge hl hh hk)
  refine ⟨D,hd,?_⟩
  calc
    _ ≤ 2^(30738+(k-30738)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^30738*2^(k-30738) := by rw [pow_add]
    _ ≤ A.card*2^(k-30738) := Nat.mul_le_mul_right _ hk'
    _ ≤ _ := hh'

theorem Law.of_siblings (t : Law p f C) (hn : 0 < n) (hs : n = m+k)
    (hb : B*k+C ≤ n*65536) (ha : Renew.Cut (Receiver h) root A)
    (hl : 10 ≤ h) (hu : h+2+I+141000 ≤ B)
    (hk : 2^β ≤ (siblings A I).card) (hp : h+2+I ≤ 65416+β) : AllCutoffs := by
  obtain ⟨_,ht⟩ := reached_routes (a:=0) (D:=0) ha hl (by decide) I
  exact t.of_size hn hs hb ht hu (hk.trans (card_le_card (siblings_subset ha I))) hp

theorem Law.of_fraction (t : Law p f C) (hn : 0 < n) (hs : n = m+k)
    (hb : B*k+C ≤ n*65536) (ha : Renew.Cut (Receiver h) root A)
    (hl : 10 ≤ h) (hu : h+2+I+141000 ≤ B)
    (hk : 2^(α+β) ≤ A.card) (hp : h+2+I ≤ 65416+β)
    (ok : A.card ≤ 2^α*(siblings A I).card) : AllCutoffs := by
  rw [pow_add] at hk
  exact t.of_siblings hn hs hb ha hl hu (Nat.le_of_mul_le_mul_left
    (hk.trans ok) (Nat.two_pow_pos _)) hp

#print axioms expand
#print axioms mixed
#print axioms Law.of_siblings
#print axioms Law.of_fraction
end CollatzLocal.Narrow.RangePlus.Wide
end
