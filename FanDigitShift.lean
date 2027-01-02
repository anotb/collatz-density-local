module
public import FanDigitBase

/-! Exact residues of singleton and adjacent two-letter guesses. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Look
open Finset
set_option maxHeartbeats 2000000

private theorem off_two (k j : ℕ) {v : List Bool} (hv : rank v ≤ 2) :
    offset (k+j) v ≡ offset (k%2+j) v [MOD 4] := by
  have h : 3^k ≡ 3^(k%2) [MOD 4] := by
    have he : 3^k = 3^(k%2) * (3^2)^(k/2) := by
      rw [← Nat.pow_mul,← Nat.pow_add,Nat.mod_add_div]
    rw [he]
    simpa using ((show 3^2 ≡ 1 [MOD 4] by decide).pow (k/2)).mul_left (3^(k%2))
  unfold offset
  rw [show k+j+2-rank v=k+(j+2-rank v) by omega,
      show k%2+j+2-rank v=k%2+(j+2-rank v) by omega, Nat.pow_add,Nat.pow_add]
  exact (h.mul_right _).mul_right _

private theorem shift_two (k j n y : ℕ) {u v : List Bool}
    (hn : 2^n ∣ 4) (hu : rank u ≤ 2) (hv : rank v ≤ 2) :
    shift n (k+j) y u v = shift n (k%2+j) y u v := by
  have eu : offset (k+j) u % 2^n = offset (k%2+j) u % 2^n := (off_two k j hu).of_dvd hn
  have ev : offset (k+j) v % 2^n = offset (k%2+j) v % 2^n := (off_two k j hv).of_dvd hn
  rw [shift,shift,eu,ev]

private theorem singleton_check : ∀ (k : Fin 2) (d u w : Bool),
    shift 1 k.val (bit d) [u] [w] = bit ((d ^^ u) ^^ w) := by decide +kernel

theorem singleton_shift (k : ℕ) (d u w : Bool) :
    shift 1 k (bit d) [u] [w] = bit ((d ^^ u) ^^ w) := by
  have h := shift_two k 0 1 (bit d) (u:=[u]) (v:=[w]) (by decide)
    (by cases u <;> decide) (by cases w <;> decide)
  exact h.trans (singleton_check ⟨k%2,Nat.mod_lt _ (by decide)⟩ d u w)

private theorem same_check : ∀ (k : Fin 2) (d a v u w : Bool),
    shift 2 (k.val+bit v+bit u) (bit d+2*bit a) [v,u] [w,u] =
      bit d + 2 * bit ((a ^^ v) ^^ w) := by decide +kernel

private theorem other_check : ∀ (k : Fin 2) (d a v u w : Bool),
    shift 2 (k.val+bit v+bit u) (bit d+2*bit a) [v,u] [w,!u] =
      bit (!d) + 2 * bit ((!((a ^^ d) ^^ decide (k.val=1))) ^^ w) := by decide +kernel

theorem same_shift (k : ℕ) (d a v u w : Bool) :
    shift 2 (k+bit v+bit u) (bit d+2*bit a) [v,u] [w,u] =
      bit d + 2 * bit ((a ^^ v) ^^ w) := by
  have h := shift_two k (bit v+bit u) 2 (bit d+2*bit a) (u:=[v,u]) (v:=[w,u]) (by decide)
    (by cases v <;> cases u <;> decide) (by cases w <;> cases u <;> decide)
  rw [← Nat.add_assoc,← Nat.add_assoc] at h
  exact h.trans (same_check ⟨k%2,Nat.mod_lt _ (by decide)⟩ d a v u w)

theorem other_shift (k : ℕ) (d a v u w : Bool) :
    shift 2 (k+bit v+bit u) (bit d+2*bit a) [v,u] [w,!u] =
      bit (!d) + 2 * bit ((!((a ^^ d) ^^ decide (k%2=1))) ^^ w) := by
  have h := shift_two k (bit v+bit u) 2 (bit d+2*bit a) (u:=[v,u]) (v:=[w,!u]) (by decide)
    (by cases v <;> cases u <;> decide) (by cases w <;> cases u <;> decide)
  rw [← Nat.add_assoc,← Nat.add_assoc] at h
  exact h.trans (other_check ⟨k%2,Nat.mod_lt _ (by decide)⟩ d a v u w)

#print axioms singleton_shift
#print axioms same_shift
#print axioms other_shift
end CollatzLocal.TritCube.Path.Fan.Look
end
end
