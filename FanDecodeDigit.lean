module
public import FanDecodePos
public import Mathlib.Data.Nat.ModEq

/-! The next code prefix depends only on the decoder state and the proposed block. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset Predict

set_option maxHeartbeats 900000

namespace Prefix

/-- Low bits of Z−J, even when J exceeds Z. -/
def pin (i Z J : ℕ) : ℕ := (Z + 2^i - J % 2^i) % 2^i

/-- On a true block this is the exact increment to the numerator.
On impossible guesses retain the prescribed modular shift. -/
def raw (k : ℕ) (u : List Bool) : ℕ :=
  if rank u ≤ k then 3^(k-rank u)*num u else offset k u

def nextZ (i k Z : ℕ) (u : List Bool) : ℕ := Z + 2^i * raw k u

theorem append_rank (w u : List Bool) : rank (w ++ u) = rank w + rank u := by
  induction w with
  | nil => simp [rank]
  | cons e w ih => simp only [List.cons_append,rank,ih,Nat.add_assoc]

theorem append_num (w u : List Bool) :
    num (w ++ u) = 2^u.length * num w + 3^(rank w) * num u := by
  induction w with
  | nil => simp [num,rank]
  | cons e w ih =>
    simp only [List.cons_append,num,rank,List.length_append,ih,Nat.pow_add,Nat.mul_add]
    ac_rfl

theorem append_qprod (Q : Bool → ℝ) (w u : List Bool) :
    qprod Q (w ++ u) = qprod Q w * qprod Q u := by
  simp [qprod]

theorem peel {x i k d Z J : ℕ} {w u : List Bool}
    (hu : u.length = d) (hk : rank (w ++ u) = k)
    (hz : x+J = Z + 2^i*num (w ++ u)) :
    rank w = k-rank u ∧ x+J = nextZ i k Z u + 2^(i+d) * num w := by
  rw [append_rank] at hk
  have h : rank w = k-rank u := by omega
  refine ⟨h,?_⟩
  rw [hz,append_num,hu,nextZ,raw,ite_eq_left (show rank u ≤ k by omega),← h,
    Nat.mul_add,Nat.pow_add]
  ac_rfl

private theorem raw_mod (k : ℕ) (u : List Bool) {d : ℕ} (hd : d ≤ 2) :
    raw k u ≡ offset k u [MOD 2^d] := by
  unfold raw
  split
  · have he : k+2-rank u = (k-rank u)+2 := by omega
    unfold offset
    rw [he, Nat.pow_add]
    have h3 : 1 ≡ 3^2 [MOD 2^d] :=
      (show 1 ≡ 3^2 [MOD 2^2] by decide).of_dvd (Nat.pow_dvd_pow _ hd)
    simpa only [Nat.mul_one] using (h3.mul_left (3^(k-rank u))).mul_right (num u)
  · exact .rfl

theorem shift_mod {d : ℕ} (hd : d ≤ 2) (k y : ℕ) (u v : List Bool) :
    shift d k y u v + raw k u ≡ y + raw k v [MOD 2^d] := by
  have hu := (raw_mod k u hd).trans (Nat.mod_modEq _ _).symm
  have hv := (Nat.mod_modEq (offset k v) (2^d)).trans (raw_mod k v hd).symm
  have hsub : offset k u % 2^d ≤ y + offset k v % 2^d + 2^d := by
    have := Nat.mod_lt (offset k u) (Nat.two_pow_pos d)
    omega
  unfold shift
  refine ((Nat.mod_modEq _ _).add hu).trans ?_
  rw [Nat.sub_add_cancel hsub]
  exact Nat.add_modulus_modEq_iff.mpr (hv.add_left y)

private theorem pin_spec (i Z J : ℕ) : pin i Z J + J ≡ Z [MOD 2^i] := by
  have hsub : J % 2^i ≤ Z + 2^i := by
    have := Nat.mod_lt J (Nat.two_pow_pos i)
    omega
  unfold pin
  refine ((Nat.mod_modEq _ _).add (Nat.mod_modEq J (2^i)).symm).trans ?_
  rw [Nat.sub_add_cancel hsub]
  exact Nat.add_modulus_modEq_iff.mpr .rfl

private theorem pin_eq {i Z J p : ℕ} (hp : p < 2^i) (h : p + J ≡ Z [MOD 2^i]) :
    pin i Z J = p := by
  have hm := Nat.ModEq.add_right_cancel' J ((pin_spec i Z J).trans h.symm)
  exact hm.eq_of_lt_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)) hp

theorem pin_code {x i Z J a : ℕ} (h : x+J = Z+2^i*a) :
    pin i Z J = x % 2^i := by
  refine pin_eq (Nat.mod_lt _ (Nat.two_pow_pos _)) ?_
  refine ((Nat.mod_modEq _ _).add_right J).trans ?_
  rw [h]
  exact Nat.add_modulus_mul_modEq_iff.mpr .rfl

private theorem digit_lt {i d p y : ℕ} (hp : p < 2^i) (hy : y < 2^d) :
    p + 2^i*y < 2^(i+d) := by
  rw [Nat.pow_add]
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ hy)
  rw [Nat.mul_succ]
  omega

theorem pin_shift {x i Z J k d a : ℕ} {u : List Bool}
    (hd : d ≤ 2) (h : x+J = nextZ i k Z u + 2^(i+d)*a) (v : List Bool) :
    pin (i+d) (nextZ i k Z v) J =
      x % 2^i + 2^i * shift d k (x / 2^i % 2^d) u v := by
  let p := x % 2^i
  let y := x / 2^i % 2^d
  let z := shift d k y u v
  have htrue : p + 2^i*y + J ≡ Z + 2^i * raw k u [MOD 2^(i+d)] := by
    unfold p y
    rw [← Nat.mod_mul, ← Nat.pow_add, ← pin_code h]
    exact pin_spec _ _ _
  have hs : p + 2^i*z + 2^i * raw k u ≡ p + 2^i*y + 2^i * raw k v [MOD 2^(i+d)] := by
    have h' := ((shift_mod hd k y u v).mul_left' (2^i)).add_left p
    rw [← Nat.pow_add, Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc] at h'
    exact h'
  refine pin_eq (digit_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.mod_lt _ (Nat.two_pow_pos _))) ?_
  apply Nat.ModEq.add_right_cancel' (2^i * raw k u)
  calc
    _ = p + 2^i*z + 2^i * raw k u + J := Nat.add_right_comm _ _ _
    _ ≡ p + 2^i*y + 2^i * raw k v + J [MOD 2^(i+d)] := hs.add_right J
    _ = p + 2^i*y + J + 2^i * raw k v := Nat.add_right_comm _ _ _
    _ ≡ Z + 2^i * raw k u + 2^i * raw k v [MOD 2^(i+d)] := htrue.add_right _
    _ = _ := Nat.add_right_comm _ _ _

#print axioms peel
#print axioms pin_shift
end Prefix
end CollatzLocal.TritCube.Path.Fan
end
end
