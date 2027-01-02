module
public import FanCertificate
public import FanRollPrior

/-!
# The two-prior test for the original block decoder

A rate certificate now controls the expected logarithm of one plus
the scaled numerator. The rank term still uses the chosen pair of
exponential moments.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Roll
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

variable {q p : Kernel} {W G H : ℕ → ℝ} {Q : Bool → ℝ} {C : ℝ}
  {A B : Finset ℕ} {l t m k F d : ℕ}

structure Sheet (m l t k F : ℕ) (q p : Kernel) (W G H : ℕ → ℝ) (Q : Bool → ℝ)
    (ε Z : ℝ) : Prop where
  tilt : Flow q W p
  mask : ∀ e, 0 < Q e
  prior : Prior G
  turn : Prior H
  debit : ∀ x, x%3 ≠ 0 →
    mean q x t (fun u => baseFee l t m W G H p Q (x,u)) ≤ Z
  lost : ∀ x, x%3 ≠ 0 → ∀ B : Finset ℕ, gain x t m k B ≤ 1/2^F →
    mean q x t (fun w => miss m B (x,w)) ≤ ε

variable {ε Z : ℝ}

theorem Sheet.win (h : Sheet m l t k F q p W G H Q ε Z)
    (hA : A.Nonempty) (hx : ∀ x ∈ A, x%3 ≠ 0)
    (hV : View l t A q Q C)
    (hB : 3/2 * (B.card:ℝ) / 3^m * 2^d ≤ 1)
    (slack : Z + C < d - ((d:ℝ)+7)*ε - 3/(256*Real.log 2)) :
    ∃ x ∈ A, 1/2^F < gain x t m k B := by
  by_contra! hno
  obtain ⟨ds,hd,hlen,hc⟩ := hV.read
  have hq := h.tilt.toFair
  have hlost : joint q A t (miss m B) ≤ ε :=
    joint_le hA (fun x ha => h.lost x (hx _ ha) B (hno _ ha))
  have hdf := decoder_of_injective l t A Q ds hV.inj h.mask hd hlen
  have hlow := lower hq hA h.prior h.turn hdf d hB hlost
  rw [joint_split h.tilt h.prior h.turn h.mask hlen hx] at hlow
  have hcost : joint q A t (baseFee l t m W G H p Q) ≤ Z :=
    joint_le hA (fun x ha => h.debit x (hx _ ha))
  exact (not_lt_of_ge (hlow.trans (add_le_add hcost hc))) slack

theorem expected_geometric {x : ℕ} (hl : 2^t ≤ 2*3^l) (h : Flow q W p) (hx : x%3 ≠ 0) (hm : m ≤ l)
    {Cw Cf w U V C E S : ℝ} {k₀ : ℕ} (hw : 1 < w)
    (weight : ∀ y, y%3 ≠ 0 → lg (W y / W x) ≤ Cw)
    (cost : mean q x t (edgeSum (fee p Q) x) ≤ Cf)
    (up : mean q x t (fun u => w^(rank u)) ≤ U)
    (down : mean q x t (fun u => (w⁻¹)^(rank u)) ≤ V)
    (cap : U / w^k₀ + V / (w⁻¹)^k₀ ≤ C)
    (over : mean q x t (fun u => (21/20:ℝ)^(rank u)) ≤ E)
    (shiftCap : mean q x t (fun u => lg (1+(num u:ℝ)/2^t)) ≤ S) :
    mean q x t (fun u => baseFee l t m W (rankPrior w k₀) turnPrior p Q (x,u)) ≤
      fixedFee l t + Cw + Cf + lg ((w+1)/(w-1) * C) +
      (lg 6 + 2*S) + 8*lg 3*E/(21/20:ℝ)^(l-m) :=
  expected_baseFee h hx weight cost (mean_prior_le h.toFair x t k₀ w U V C hw up down cap)
    (mean_turns_le h.toFair x t l hl S shiftCap) (mean_overrun_le h.toFair x t m l hm E over)


#print axioms Sheet.win
#print axioms expected_geometric
end CollatzLocal.TritCube.Path.Fan.Roll
end
end
