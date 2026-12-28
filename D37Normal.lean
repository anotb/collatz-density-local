module
public import D37NormalData
public import Level.Five.GateNarrowGaussNormal

/-! Match the 256-cell blocks to the earlier directed Mills-ratio calculation. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Normal
open CollatzLocal.Narrow.Gauss CollatzLocal.Narrow.LiftReplay

def blockBits (r : Nat) : Nat := 28 * min 256 (15325 - 256 * r)

def same (r : Nat) : Prop :=
  lowerBlock r % (2 ^ blockBits r) = (packedLower >>> (7168*r)) % (2 ^ blockBits r) ∧
  upperBlock r % (2 ^ blockBits r) = (packedUpper >>> (7168*r)) % (2 ^ blockBits r)

instance (r : Nat) : Decidable (same r) := by unfold same; infer_instance

def audit : Nat → Bool
  | 0 => true
  | n + 1 => decide (same n) && audit n

theorem of_audit {n r : Nat} (h : audit n = true) (hr : r < n) : same r := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [audit, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with h' | h'
    · rw [h']
      exact of_decide_eq_true h.1
    · exact ih h.2 h'

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem common_blocks : audit 60 = true := by decide +kernel

theorem keep_bits (a j m : Nat) (hj : j + 28 ≤ m) :
    bits (a % 2^m) j 28 = bits a j 28 := by
  unfold bits
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← Nat.pow_add,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hj)]

theorem table_entry {i : Nat} (hi : i < 15325) (a : Nat) (f : Nat → Nat)
    (hf : f (i/256) % 2 ^ blockBits (i/256) = (a >>> (7168*(i/256))) % 2 ^ blockBits (i/256)) :
    (f (i / 256) >>> (28*(i % 256))) % 268435456 = bits a (28*i) 28 := by
  have hj : 28*(i%256)+28 ≤ blockBits (i/256) := by unfold blockBits; omega
  change bits (f (i/256)) (28*(i%256)) 28 = _
  rw [← keep_bits _ _ _ hj, hf, keep_bits _ _ _ hj]
  unfold bits
  rw [← Nat.shiftRight_add, show 7168*(i/256)+28*(i%256) = 28*i by omega]

theorem normal_table {i : Nat} (hi : i < 15325) :
    cdf (6 - (i : ℝ) / 512) ^ 65536 * 2 ^ lower i ≤ 1 ∧
    1 ≤ cdf (6 - (i : ℝ) / 512) ^ 65536 * 2 ^ upper i := by
  have h := of_audit (r := i/256) common_blocks (by omega)
  unfold lower upper
  rw [table_entry hi packedLower lowerBlock h.1, table_entry hi packedUpper upperBlock h.2]
  exact Mesh.normal_table hi

#print axioms common_blocks
#print axioms normal_table
end CollatzLocal.Narrow.DensityRoute.Port.Normal
end
