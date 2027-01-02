module
public import FanTideReadDefs

/-! The last five trits survive reading the reversed mask from right to left. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Read
open Finset Prefix
set_option maxHeartbeats 1200000

theorem address {l t k : ℕ} {a : Item}
    (h : sound t a) (hr : rank a.2 = k) (hk : k+5 ≤ l) :
    walk a.1 a.2 % 243 = (spot l t a / 3^k) % 243 := by
  have hh : spot l t a + num a.2 ≡ 3^k * walk a.1 a.2 + num a.2 [MOD 3^l] := by
    rw [← spot_eq h, ← hr, affine h.1, h.2]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_right]
    exact Nat.mod_mod _ _
  have hd : 3^k * 243 ∣ 3^l := by
    rw [show (243:ℕ) = 3^5 by decide,← Nat.pow_add]
    exact Nat.pow_dvd_pow _ hk
  have he := (Nat.ModEq.add_right_cancel' _ hh).of_dvd hd
  unfold Nat.ModEq at he
  have hm := congrArg (fun z => z / 3^k) he
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
    Nat.mul_div_cancel_left _ (show 0 < 3^k from Nat.pow_pos (by decide))] at hm
  exact hm.symm

theorem snoc_walk (x : ℕ) (w : List Bool) (e : Bool) :
    walk x (w ++ [e]) = move (walk x w) e := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => exact ih (move x b)

theorem snoc_good {x : ℕ} {w : List Bool} {e : Bool} (h : good x (w ++ [e])) :
    good x w ∧ legal (walk x w) e := by
  induction w generalizing x with
  | nil => exact ⟨trivial,h.1⟩
  | cons b w ih =>
    have ha := ih h.2
    exact ⟨⟨h.1,ha.1⟩,ha.2⟩

def undo (y : ℕ) (e : Bool) := 122 * (3^(bit e)*y+bit e)

theorem undo_mod {x y : ℕ} {e : Bool} (he : legal x e)
    (h : move x e % 243 = y % 243) : x % 243 = undo y e % 243 := by
  cases e <;> simp [move,legal,undo,bit] at * <;> omega

structure Slice (A : Finset ℕ) (r : ℕ → ℕ) (i n k Z J y : ℕ) (a : Item)
    : Prop extends Node A r i n k Z J a where
  unit : a.1 % 3 ≠ 0
  path : good a.1 a.2
  last : walk a.1 a.2 % 243 = y % 243

variable {A : Finset ℕ} {r : ℕ → ℕ} {i n k Z J y : ℕ} {a : Item} {e : Bool}

theorem Slice.end_unit (h : Slice A r i n k Z J y a) : y % 3 ≠ 0 := by
  have h' := walk_unit h.unit h.path
  have hm := h.last
  omega

theorem recover_snoc (he : block n a = [e]) :
    (cut n a).2 ++ [e] = a.2 := by
  rw [← he,recover]

theorem Slice.trim (h : Slice A r i (1+n) k Z J y a) (he : block n a = [e]) :
    Slice A r (i+1) n (k-rank [e]) (nextZ i k Z [e]) J (undo y e) (cut n a) := by
  have hg : good a.1 ((cut n a).2 ++ [e]) := by rw [recover_snoc he]; exact h.path
  have hm := h.last
  rw [← recover_snoc he,snoc_walk] at hm
  exact ⟨h.toNode.trim he,h.unit,(snoc_good hg).1,undo_mod (snoc_good hg).2 hm⟩

#print axioms address
#print axioms Slice.trim
end CollatzLocal.TritCube.Path.Fan.Tide.Read
end
end
