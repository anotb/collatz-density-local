module
public import FanTideReadPrice
public import FanTideReadNode
import Mathlib.Tactic.Ring

/-! Cutting a genuine word by one letter pays exactly its share of the common pool. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Read
open Finset Prefix
set_option maxHeartbeats 1200000

def amount (A : Finset ℕ) (r : ℕ → ℕ) (i n : ℕ) (a : Item) : ℝ :=
  2^n * edgeProduct maskP a.1 a.2 / den A r a.1 i a.1 a.2

theorem product_snoc (x : ℕ) (w : List Bool) (e : Bool) :
    edgeProduct maskP x (w ++ [e]) = edgeProduct maskP x w * maskP (walk x w) e := by
  induction w generalizing x with
  | nil => simp [edgeProduct,walk]
  | cons v w ih => rw [List.cons_append,edgeProduct,ih,edgeProduct,walk,mul_assoc]

theorem den_snoc (A : Finset ℕ) (r : ℕ → ℕ) (x i y : ℕ) (w : List Bool) (e : Bool) :
    den A r x i y (w ++ [e]) =
      den A r x (i+1) y w * (1 + B (walk y w) e * signedBias A r x i) := by
  induction w generalizing y with
  | nil => simp [den,walk]
  | cons v w ih =>
    rw [List.cons_append,den,ih,den,walk,List.length_append,List.length_singleton,
      show i+(w.length+1) = i+1+w.length by omega,mul_assoc]

variable {A : Finset ℕ} {r : ℕ → ℕ} {i n k Z J y : ℕ} {a : Item} {e : Bool}

theorem Slice.product (h : Slice A r i (1+n) k Z J y a) (he : block n a = [e]) :
    edgeProduct maskP a.1 a.2 = edgeProduct maskP a.1 (cut n a).2 * coin y e := by
  have hm := h.last
  rw [← recover_snoc he,snoc_walk] at hm
  have hu : move (walk a.1 (cut n a).2) e % 3 ≠ 0 := by
    have hy := h.end_unit
    omega
  rw [← recover_snoc he,product_snoc,maskP_coin _ _ hu,coin,coin,chi_congr hm]

theorem Slice.den (h : Slice A r i (1+n) k Z J y a) (he : block n a = [e]) :
    den A r a.1 i a.1 a.2 =
      den A r a.1 (i+1) a.1 (cut n a).2 * D A r (coin y) a.1 i 1 k [e] := by
  have hm := h.last
  rw [← recover_snoc he,snoc_walk] at hm
  rw [← recover_snoc he,den_snoc,D_coin r h.mem,B,chi_congr hm]

private theorem cancel_pool {d D : ℝ} (p u s : ℝ) (hd : D ≠ 0) :
    2^(1+n) * (p*u) / (d*D) * (D*s) = 2^1 * (u * (2^n*p/d)) * s := by
  have hh : (2:ℝ)^(1+n) * (p*u) / (d*D) =
      (2^(1+n) * (p*u) / d) / D := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hh,← mul_assoc _ D s,div_mul_cancel₀ _ hd,pow_add]
  ring

theorem reweight (h : Slice A r i (1+n) k Z J y a)
    {v : List Bool} (hv : block n a = v) :
    amount A r i (1+n) a * pool A r (coin y) i 1 k Z J =
      2^1 * (qprod (coin y) v * amount A r (i+1) n (cut n a)) * slots A r i Z J := by
  have hlen : v.length = 1 := hv ▸ h.toNode.length_block
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp hlen
  have hp : 0 < D A r (coin y) a.1 i 1 k [e] :=
    D_pos (coin_pos h.end_unit) h.mem rfl
  rw [h.toNode.pool_eq (by decide),hv,amount,amount,h.product hv,h.den hv]
  simp only [qprod,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    show (cut n a).1 = a.1 from rfl]
  exact cancel_pool _ _ _ hp.ne'

#print axioms den_snoc
#print axioms reweight
end CollatzLocal.TritCube.Path.Fan.Tide.Read
end
end
