module
public import TritCubePath
public import Mathlib.Data.Finset.Prod

/-!
# Counting terminal labels at fixed length and rank

A label keeps the input code shifted by the numerator of the path. It is
congruent to the shifted terminal value modulo every available power of 3.
One terminal residue and one quotient suffice to encode the label.
-/

@[expose] public section
namespace CollatzLocal.TritCube.Path
open Finset

def code (l t x : ℕ) : ℕ := (2^t*x)%3^l

def key (l t x : ℕ) (w : List Bool) : ℕ := code l t x + 2^(t+33) - num w

private theorem balance {l t k x : ℕ} {w : List Bool} (ax : good x w)
    (lw : w.length = t) (rw : rank w = k) (bw : num w < 2^(t+33)) :
    key l t x w + 3^l * (2^t*x/3^l) = 2^(t+33) + 3^k * walk x w := by
  have h := affine ax
  rw [lw,rw] at h
  have hd : code l t x + 3^l * (2^t*x/3^l) = 2^t*x := Nat.mod_add_div _ _
  unfold key
  omega

private theorem factor {l k m : ℕ} (hk : k+m ≤ l) :
    3^l = 3^k * 3^m * 3^(l-(k+m)) := by
  rw [← pow_add, ← pow_add, Nat.add_sub_of_le hk]

private theorem residue {l t k m x : ℕ} {w : List Bool} (hk : k+m ≤ l)
    (ax : good x w) (lw : w.length = t) (rw : rank w = k) (bw : num w < 2^(t+33)) :
    key l t x w % (3^k*3^m) = (2^(t+33) + 3^k * (walk x w % 3^m)) % (3^k*3^m) := by
  let q := 2^t*x/3^l
  calc
    _ = (key l t x w + 3^l * q) % (3^k*3^m) := by
      rw [factor hk, Nat.mul_assoc (3^k*3^m), Nat.add_mul_mod_self_left]
    _ = (2^(t+33) + 3^k * walk x w) % (3^k*3^m) := by rw [balance ax lw rw bw]
    _ = _ := by rw [← Nat.add_mod_mod, Nat.mul_mod_mul_left]

theorem labels (l t k m : ℕ) (ht : 2^t ≤ 2*3^l) (hm : 4 ≤ m) (hk : k+m ≤ l)
    (E : Finset ℕ) :
    ∃ B : Finset ℕ, B.card * 3^k * 3^m ≤ 2^35 * E.card * 3^l ∧
      ∀ (x : ℕ) (w : List Bool), good x w → w.length = t → rank w = k →
        num w < 2^(t+33) → walk x w % 3^m ∈ E → key l t x w ∈ B := by
  let D := 3^k*3^m
  let Q := 2^35 * 3^(l-(k+m))
  let pack (p : ℕ × ℕ) := (2^(t+33) + 3^k * p.1) % D + D * p.2
  refine ⟨(E ×ˢ range Q).image pack, ?_, ?_⟩
  · calc
      _ ≤ (E ×ˢ range Q).card * 3^k * 3^m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_image_le)
      _ = _ := by
        rw [card_product, card_range, factor hk]
        unfold Q
        ac_rfl
  intro x w ax lw rw bw hE
  have hcode : code l t x < 3^l := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hbound : key l t x w < 2^35 * 3^l := by
    unfold key
    rw [pow_add]
    omega
  have hD : 0 < D := by
    unfold D
    rw [← pow_add]
    exact lt_of_lt_of_le (show 0 < 3^4 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have hq : key l t x w / D < Q := by
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    calc
      _ < 2^35 * 3^l := hbound
      _ = Q * D := by rw [factor hk]; unfold Q D; ac_rfl
  refine mem_image.mpr ⟨(walk x w % 3^m, key l t x w / D),
      mk_mem_product hE (mem_range.mpr hq), ?_⟩
  change (2^(t+33) + 3^k * (walk x w % 3^m)) % (3^k*3^m) +
    D * (key l t x w / D) = _
  rw [← residue hk ax lw rw bw]
  exact Nat.mod_add_div _ _

theorem unique_label (l t k m : ℕ) (hm : 4 ≤ m) (hk : k+m ≤ l) (x y : ℕ)
    (u w : List Bool) (ax : good x u) (ay : good y w) (lu : u.length=t) (lw : w.length=t)
    (ru : rank u=k) (rw : rank w=k) (bu : num u < 2^(t+33)) (bw : num w < 2^(t+33))
    (he : key l t x u = key l t y w) : walk x u %81 = walk y w %81 := by
  let qx := 2^t*x/3^l
  let qy := 2^t*y/3^l
  have hx := balance (l:=l) ax lu ru bu
  have hy := balance (l:=l) ay lw rw bw
  have hf : 3^l = 3^k * (81 * 3^(l-(k+4))) := by
    rw [factor (show k+4 ≤ l by omega), Nat.mul_assoc]
    rfl
  have hxy : 3^k * walk x u + 3^l*qy = 3^k * walk y w + 3^l*qx := by
    unfold qx qy
    omega
  rw [hf, Nat.mul_assoc (3^k), Nat.mul_assoc (3^k), ← Nat.mul_add, ← Nat.mul_add] at hxy
  have h := congrArg (fun z => z % 81) (Nat.mul_left_cancel (Nat.pow_pos (by decide)) hxy)
  simpa only [Nat.mul_assoc, Nat.add_mul_mod_self_left] using h

#print axioms labels
#print axioms unique_label
end CollatzLocal.TritCube.Path
end
