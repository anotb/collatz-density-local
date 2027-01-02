module
public import FanForecast
public import FanCertificate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Using the sequential decoder in the existing density comparison

The other charges are invariant under exchanging decoders. At each live
word the change in information is exactly the change in logarithmic price.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Forecast
open Finset Prefix
set_option maxHeartbeats 1500000

open scoped Classical

variable {q p : Kernel} {W G : ℕ → ℝ} {Q : Bool → ℝ} {ε H C : ℝ}
  {A B : Finset ℕ} {l t m k F d s : ℕ}

private theorem exchange {U V : Item → ℝ} {a : Item} (hG : Prior G)
    (ha : a ∈ live l t A q) (hU : 0 < U a) (hV : 0 < V a) :
    info l t m A q G U a + lg (U a) = info l t m A q G V a + lg (V a) := by
  have hg := hG.pos (rank a.2)
  have hu' : 0 < refMass l t m G U a := by unfold refMass; positivity
  have hv' : 0 < refMass l t m G V a := by unfold refMass; positivity
  rw [info,info,lg_divide (live_mass ha) hu',lg_divide (live_mass ha) hv',
    refMass,refMass,lg_mul (by positivity) hU.ne',lg_mul (by positivity) hV.ne']
  ring

theorem split_info (h : Flow q W p) (hG : Prior G) (hQ : ∀ e, 0 < Q e) (hs : s < t)
    {a : Item} (ha : a ∈ live l t A q) (hx : a.1%3 ≠ 0) :
    info l t m A q G (decode l t A Q s) a =
    baseFee l t m W G p Q a + reader l t A Q s a := by
  obtain ⟨hu,_,hw⟩ := live_good h.toFair ha
  have hlen : [t].sum = t := by simp
  have hw' := hw.trans hlen.symm
  have hc := exchange (m:=m) (U:=decode l t A Q s) (V:=Fan.decode l t A Q [t]) hG ha
    (decode_pos hQ hu hw) (Fan.decode_pos hQ hu hw')
  rw [Fan.split_info h hG hQ hlen ha hx,lg_decode hQ hu hw hs,Fan.lg_decode hQ hu hw',
    Fan.reader] at hc
  linarith only [hc]

theorem joint_split (h : Flow q W p) (hG : Prior G) (hQ : ∀ e, 0 < Q e) (hs : s < t)
    (hx : ∀ x ∈ A, x%3 ≠ 0) :
    joint q A t (info l t m A q G (decode l t A Q s)) =
    joint q A t (baseFee l t m W G p Q) + joint q A t (reader l t A Q s) := by
  simp only [joint_live h.toFair l,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [split_info h hG hQ hs ha (hx _ (live_good h.toFair ha).1),mul_add]

theorem win (h : Sheet m l t k F q p W G Q ε H)
    (hA : A.Nonempty) (hx : ∀ x ∈ A, x%3 ≠ 0)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y)
    (hs : s < t) (read : joint q A t (reader l t A Q s) ≤ C)
    (hB : 3/2 * (B.card:ℝ) / 3^m * 2^d ≤ 1)
    (slack : H + C < d - ((d:ℝ)+7)*ε - 3/(256*Real.log 2)) :
    ∃ x ∈ A, 1/2^F < gain x t m k B := by
  by_contra! hno
  have hlost : joint q A t (miss m B) ≤ ε :=
    joint_le hA (fun x ha => h.lost x (hx _ ha) B (hno _ ha))
  have hdf := decoder l t A Q s inj h.mask
  have hlow := lower h.tilt.toFair hA h.prior hdf d hB hlost
  rw [joint_split h.tilt h.prior h.mask hs hx] at hlow
  have hcost : joint q A t (baseFee l t m W G p Q) ≤ H :=
    joint_le hA (fun x ha => h.debit x (hx _ ha))
  exact (not_lt_of_ge (hlow.trans (add_le_add hcost read))) slack

#print axioms split_info
#print axioms joint_split
#print axioms win
end CollatzLocal.TritCube.Path.Fan.Forecast
end
end
