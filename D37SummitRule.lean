module
public import D37SummitCore
public import D37SummitLaw
public import D37LadderRule

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Summit
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Premium (exp)
open Lite (Witness D K B Coarse Valid Advance)
open Ladder (Entry Ready Stair bad_tiers initial invoice payment payment_eq)
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime

variable {G : Finset ℕ} {k d i z m n x : ℕ} {w p : ℕ → ℕ}
def SourceCell (w : ℕ → ℕ) (G : Finset ℕ) (i : ℕ) :=
  Cell (Coarse G 340 (w i)) 340

theorem first_cell {s : Witness} (hr : Ready w p k s n)
    (seed : Entry w p k G) (hi : i < k) :
    Valid (SourceCell w G i) (s.coarse i 0) := by
  have h : Ladder.initial p s i = true := Prior.scan_at hr.first (Nat.zero_le i) (by omega)
  simp only [Ladder.initial,Bool.and_eq_true,decide_eq_true_eq] at h
  have hi' := Ladder.first_cell hr seed hi
  unfold Valid Ladder.SourceCell at hi'
  unfold Valid SourceCell
  rw [h.1.1.1,h.1.1.2] at hi' ⊢
  exact hi'

private theorem round_coarse {e : ℕ} (h : x^65536 * 2^(256*e) ≤ m^65536)
    (he : e < 4096) : x * 274877906944 ≤ m * Prior.upper e := by
  have hu : x^256*2^e ≤ m^256 := by
    apply (Nat.pow_le_pow_iff_left (by decide : (256:ℕ) ≠ 0)).mp
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul, Nat.mul_comm e]
    exact h
  apply (Nat.pow_le_pow_iff_left (by decide : (256:ℕ) ≠ 0)).mp
  calc
    _ = x^256 * 2^9728 := by rw [mul_pow,show (274877906944:ℕ)^256 = 2^9728 by decide +kernel]
    _ ≤ x^256 * (Prior.upper e ^ 256 * 2^e) :=
      Nat.mul_le_mul_left _ (Prior.upper_enclosed he)
    _ = x^256 * 2^e * Prior.upper e ^ 256 := by rw [mul_assoc,mul_comm (2^e)]
    _ ≤ m^256 * Prior.upper e ^ 256 := Nat.mul_le_mul_right _ hu
    _ = _ := (mul_pow _ _ _).symm

private theorem finish_price {p : ℕ} (he : d = 256 * (d/256))
    (hp : p^256 * 2^(d/256) ≤ 2^13056)
    (hx : x * 2^51 ≤ m*p) : x^65536 * 2^d ≤ m^65536 := by
  have h : x^256*2^(d/256) ≤ m^256 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^13056)
    calc
      _ = (x*2^51)^256 * 2^(d/256) := by rw [mul_pow,← pow_mul,mul_right_comm,show (51:ℕ)*256=13056 by decide]
      _ ≤ (m*p)^256 * 2^(d/256) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)
      _ = m^256 * (p^256 * 2^(d/256)) := by rw [mul_pow,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  have hf := Nat.pow_le_pow_left h 256
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul, Nat.mul_comm (d/256), ← he] at hf
  exact hf


private theorem paid {f : ℕ → ℕ}
    (hy : 8192*x ≤ (w 0*m + ∑ j ∈ range k, (w (j+1)-w j)*f j)*n)
    (h : ∀ j < k, (f j)^65536 * 2^(256*exp z j) ≤ m^65536) :
    x * 2^51 ≤ (m*n)*payment w z k := by
  have hs : (w 0*m + ∑ j ∈ range k, (w (j+1)-w j)*f j)*274877906944 ≤ m*payment w z k := by
    rw [payment_eq,add_mul,mul_add,sum_mul,mul_sum]
    refine Nat.add_le_add (le_of_eq (by ring)) (sum_le_sum fun j hj => ?_)
    rw [mul_assoc,mul_left_comm m]
    exact Nat.mul_le_mul_left _ (round_coarse (h j (mem_range.mp hj)) (Nat.mod_lt _ (by decide)))
  calc
    _ = 8192*x*274877906944 := by ring
    _ ≤ ((w 0*m + ∑ j ∈ range k, (w (j+1)-w j)*f j)*n)*274877906944 := Nat.mul_le_mul_right _ hy
    _ ≤ (m*payment w z k)*n := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ hs
    _ = _ := by ring

theorem stairs (hw : w k = 8192) (G : Finset ℕ) :
    Stair w k (SourceCell w G) (Cell G 1560) := by
  intro z hz h i hi
  simp only [invoice,Bool.and_eq_true,decide_eq_true_eq] at hz
  let R := 13*K z
  let C := 60*K z + 8*B z
  change bad G 1610 R C i ^65536 * 2^(D z) ≤ (3^(1610+R-1))^65536
  have he : 3^(1610+R-1) = 3^(390+R-1)*3^1220 := by
    rw [← pow_add,show 390+R-1+1220=1610+R-1 by omega]
  rw [he]

  exact finish_price hz.1 hz.2
    (paid (z:=z) (f:=fun j => bad (Coarse G 340 (w j)) 390 R C i)
      (bad_tiers hw G R C i) (fun j hj => h j hj i hi))

theorem run {s : Witness} (hr : Ready w p k s n) (hs : s.profile = profile)
    (h : Entry w p k G) (hm : Geometry) : Valid (Cell G 1560) (s.fine n) := by
  have hc (i : ℕ) (_hi : i < k) : Advance (SourceCell w G i) :=
    advance (Coarse G 340 (w i)) 340
  have hh (i : ℕ) (hi : i < k) (j : ℕ) (hj : j ≤ s.top i) :
      Valid (SourceCell w G i) (s.coarse i j) :=
    sheet_sound hr hs hi (hc _ hi) (laws hm _ 340) (first_cell hr h hi) hj
  exact fine_sound hr hs (advance G 1560) hc (laws hm G 1560) hh
    (stairs hr.terminal G) (Nat.le_refl n)


#print axioms first_cell
#print axioms stairs
#print axioms run
end CollatzLocal.Narrow.DensityRoute.Port.Summit
end
