module

public import Level.Header.Book

/-!
# Moving back ten odd steps at a time

In the higher coordinate, every legal row acts by multiplication by
2^D and translation by a constant. The same constant works on all
positive integers in a class.
-/

@[expose] public section
namespace FourRoute.Wide

open Finset
open scoped Pointwise
open Route (P)

def base (D : ℕ) (z y : ℤ) : ℤ := 2 ^ D * z - 59049 * y

def cost (D : ℕ) (z y t : ℤ) : ℤ := base D z y - Q * t

def IsShift (D : ℕ) (z y t : ℤ) : Prop := Row 10 D (cost D z y t)

noncomputable def shifts (n D : ℕ) (z y : ℤ) : Finset (ZMod (P n)) := by
  classical
  exact univ.filter fun t => ∃ v : ℤ, IsShift D z y v ∧ (v : ZMod (P n)) = t

theorem mem_shifts {n D : ℕ} {z y : ℤ} {t : ZMod (P n)} :
    t ∈ shifts n D z y ↔ ∃ v : ℤ, IsShift D z y v ∧ (v : ZMod (P n)) = t := by
  classical
  simp [shifts]

theorem IsShift.mem {D : ℕ} {z y v : ℤ} (h : IsShift D z y v) (n : ℕ) :
    (v : ZMod (P n)) ∈ shifts n D z y :=
  mem_shifts.mpr ⟨v, h, rfl⟩

/-- A block can feed a previously reachable class. -/
def Link (n D : ℕ) (p r : ℤ → Prop) : Prop :=
  ∀ z y : ℤ, ¬ (3 : ℤ) ∣ z → ¬ (3 : ℤ) ∣ y →
    ∀ x t : ZMod (P n), t ∈ shifts n D z y →
      p (y + 3 * (((2 : ZMod (P n)) ^ D * x + t).val : ℤ)) →
        r (z + Q * (x.val : ℤ))

theorem base_unit {D : ℕ} {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y : ℤ) :
    ¬ (3 : ℤ) ∣ base D z y := by
  have hy : (3 : ℤ) ∣ 59049 * y := dvd_mul_of_dvd_left (by norm_num) _
  rw [base, dvd_sub_left hy]
  intro h
  have h2 := Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd h).resolve_right hz)
  norm_num at h2

theorem complete {r W B D : ℕ} (h : Header r W)
    (hr : 1 ≤ r) (hB : 1 ≤ B) {z : ℤ} (hz : ¬ (3 : ℤ) ∣ z) (y a : ℤ) :
    ∃ v t, Row r W v ∧ cost D z y t = v * 2 ^ B + 3 ^ r * a := by
  have hh : (3 : ℤ) ∣ 3 ^ r * a :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : r ≠ 0)) _
  have hx : ¬ (3 : ℤ) ∣ base D z y - 3 ^ r * a := by
    rw [dvd_sub_left hh]
    exact base_unit hz y
  obtain ⟨v, hv, he⟩ := h hB _ hx
  obtain ⟨t, ht⟩ := he.dvd
  exact ⟨v, t, hv, by unfold cost; rw [← ht]; ring⟩

theorem affine {D : ℕ} {z y t : ℤ}
    (A : ℤ) : 2 ^ D * (z + Q * A) - cost D z y t =
      59049 * (y + 3 * (2 ^ D * A + t)) := by
  unfold cost base Q
  ring

/-- Every allowed translation is realized for each positive representative
of the input, with ten odd departures and exactly D halvings. -/
theorem block_trace {n D u : ℕ} {z y : ℤ} (hn : 1 ≤ n) (hu : 0 < u)
    (x t : ZMod (P n)) (ht : t ∈ shifts n D z y)
    (hin : (u : ℤ) ≡ z + Q * (x.val : ℤ) [ZMOD (3 : ℤ) ^ (n + 10)]) :
    ∃ v : ℕ, Trace u v 10 D ∧
      (v : ℤ) ≡ y + 3 * (((2 : ZMod (P n)) ^ D * x + t).val : ℤ) [ZMOD (3 : ℤ) ^ n] := by
  obtain ⟨a, ha, hat⟩ := mem_shifts.mp ht
  obtain ⟨c, hc⟩ := Int.modEq_iff_add_fac.mp hin.symm
  have hp : (3 : ℤ) ^ n = 3 * (P n : ℤ) := by
    unfold P
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hn]
  let A : ℤ := x.val + (P n : ℤ) * c
  have hA : (u : ℤ) = z + Q * A := by
    rw [hc, pow_add, hp]
    unfold Q A
    ring
  obtain ⟨v, hv, hpath⟩ := Row.trace ha hu (by rw [hA]; exact affine A :
    (2 : ℤ) ^ D * u - cost D z y a = 59049 * (y + 3 * (2 ^ D * A + a)))
  let B := (2 : ZMod (P n)) ^ D * x + t
  have hB : ((2 ^ D * A + a : ℤ) : ZMod (P n)) = ((B.val : ℤ) : ZMod (P n)) := by
    simp [A, hat, B]
  have hm := (ZMod.intCast_eq_intCast_iff _ _ (P n)).mp hB
  refine ⟨v, hpath, ?_⟩
  rw [hv, hp]
  exact (hm.mul_left' (c := 3)).add_left y

end FourRoute.Wide
end
