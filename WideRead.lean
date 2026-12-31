module

public import WideKernel
public import PlusRead
import all Level.Five.GateNarrowTreeGather

/-!
# Soundness of the short gather

For a < 5 and b < a, the low-index carry from a*h+b is smaller than a.
The cyclic entry recovered from a fourfold copy therefore agrees with
the full gather, independently of the contents of the packets.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Wide
open CollatzLocal.Batch Pack

variable {n r k h i j a b d : ℕ} {w v l q : ℕ → ℕ}

private theorem select4_digit (hn : 6 ≤ n) (hk : n ≤ 2^k)
    (ha : 2 ≤ a) (ha' : a ≤ 4) {o : ℕ} (ho : o < a) (hj : j < n) (x : ℕ) :
    digit (select4 n k x a o) j = digit (clean n x) ((o+a*j)%n) := by
  have hp : 0 < n := by omega
  have hu := Nat.mul_le_mul ha' (show j+1 ≤ n from hj)
  rw [Nat.mul_succ] at hu
  have hlim : (o+a*j)/n < 2^2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  let t := copiesOf n (clean n x) 2
  have he : digit (gather a (t >>> (64*o)) k 0) j =
      digit (clean n x) ((o+a*j)%n) := by
    rw [Pack.read ha (hj.trans_le hk),digit_drop]
    have hh := Pack.copies_digit (Pack.clean_lt n x) hlim (Nat.mod_lt (o+a*j) hp)
    rw [Nat.div_add_mod] at hh
    exact hh
  exact (Pack.clean_eq hj (he.trans_le (clean_le (Nat.mod_lt _ hp) x))).trans he

private theorem pick4_eq (hn : 6 ≤ n) (hk : n ≤ 2^k) (hh : h < r)
    (ha : 2 ≤ a) (ha' : a ≤ 4) (hb : b < a) (p : ℕ → ℕ) :
    pick4 n r k p h a b = pick n r k p h a b := by
  have hp : 0 < r := by omega
  have ho : (a*h+b)/r < a := (Nat.div_lt_iff_lt_mul hp).mpr (by
    have hx := Nat.mul_le_mul_left a (show h+1 ≤ r from hh)
    rw [Nat.mul_succ] at hx
    omega)
  rw [read_pick hn hk hh ha (by omega) (by omega)]
  refine digits_eq (Pack.clean_lt _ _) ?_
  intro j hj
  have he : a*(h+r*j)+b = a*h+b + r*(a*j) := by ring
  dsimp only [pick4]
  rw [select4_digit hn hk ha ha' ho hj,value,he,
    Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp]

theorem fast_eq (hn : 6 ≤ n) (hk : n ≤ 2^k) (hh : h < r) :
    fast n r k a b d w v l q h = test n r k a b d w v l q h := by
  have lower (x y : ℕ) (hx : 2 ≤ x) (hx' : x ≤ 4) (hy : y < x) :=
    pick4_eq hn hk hh hx hx' hy
  have upper (z : ℕ) (hz : z ≤ 2) := pick4_eq hn hk
    (by omega : 3*h+z < 3*r) (a:=4) (b:=1) (by decide) le_rfl (by decide)
  simp only [fast,test,
    lower 3 0 (by decide) (by decide) (by decide),
    lower 3 1 (by decide) (by decide) (by decide),
    lower 3 2 (by decide) (by decide) (by decide),
    lower 4 1 (by decide) (by decide) (by decide),
    lower 2 1 (by decide) (by decide) (by decide),
    upper 0 (by decide),upper 1 (by decide),upper 2 le_rfl]

#print axioms fast_eq
end CollatzLocal.Narrow.RangePlus.Wide
end
