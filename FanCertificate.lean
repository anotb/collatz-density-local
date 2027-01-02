module
public import FanCharge
public import FanDecode
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A finite dispersion test with two permissible ways of decoding every inverse word. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000

variable {q p : Kernel} {W G : ℕ → ℝ} {Q : Bool → ℝ} {U C : ℝ}
  {A B : Finset ℕ} {l t m k F d : ℕ}

structure Sheet (m l t k F : ℕ) (q p : Kernel) (W G : ℕ → ℝ) (Q : Bool → ℝ)
    (ε H : ℝ) : Prop where
  tilt : Flow q W p
  mask : ∀ e, 0 < Q e
  prior : Prior G
  debit : ∀ x, x%3 ≠ 0 →
    mean q x t (fun u => baseFee l t m W G p Q (x,u)) ≤ H
  lost : ∀ x, x%3 ≠ 0 → ∀ B : Finset ℕ, gain x t m k B ≤ 1/2^F →
    mean q x t (fun w => miss m B (x,w)) ≤ ε

structure View (l t : ℕ) (A : Finset ℕ) (q : Kernel) (Q : Bool → ℝ) (C : ℝ) : Prop where
  inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y
  read : ∃ ds : List ℕ, (∀ d ∈ ds, d ≤ 2) ∧ ds.sum = t ∧
    joint q A t (reader l t A Q ds) ≤ C

variable {ε H : ℝ}

theorem Sheet.win (h : Sheet m l t k F q p W G Q ε H)
    (hA : A.Nonempty) (hx : ∀ x ∈ A, x%3 ≠ 0)
    (hV : View l t A q Q C)
    (hB : 3/2 * (B.card:ℝ) / 3^m * 2^d ≤ 1)
    (slack : H + C < d - ((d:ℝ)+7)*ε - 3/(256*Real.log 2)) :
    ∃ x ∈ A, 1/2^F < gain x t m k B := by
  by_contra! hno
  obtain ⟨ds,hd,hlen,hc⟩ := hV.read
  have hq := h.tilt.toFair
  have hlost : joint q A t (miss m B) ≤ ε :=
    joint_le hA (fun x ha => h.lost x (hx _ ha) B (hno _ ha))
  have hdf := decoder_of_injective l t A Q ds hV.inj h.mask hd hlen
  have hlow := lower hq hA h.prior hdf d hB hlost
  rw [joint_split h.tilt h.prior h.mask hlen hx] at hlow
  have hcost : joint q A t (baseFee l t m W G p Q) ≤ H :=
    joint_le hA (fun x ha => h.debit x (hx _ ha))
  exact (not_lt_of_ge (hlow.trans (add_le_add hcost hc))) slack

theorem view_two {ds es : List ℕ}
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y)
    (hd : ∀ d ∈ ds, d ≤ 2) (hd' : ds.sum = t)
    (he : ∀ e ∈ es, e ≤ 2) (he' : es.sum = t)
    (both : joint q A t (reader l t A Q ds) +
      joint q A t (reader l t A Q es) ≤ 2*C) :
    View l t A q Q C := by
  refine ⟨inj,?_⟩
  by_cases h : joint q A t (reader l t A Q ds) ≤ C
  · exact ⟨ds,hd,hd',h⟩
  exact ⟨es,he,he',by linarith⟩

#print axioms Sheet.win
#print axioms view_two
end CollatzLocal.TritCube.Path.Fan
end
end
