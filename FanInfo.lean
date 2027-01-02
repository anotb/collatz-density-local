module
public import FanFlow
public import FanKL
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact price of every path on the changing address space, including overrun. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000

variable {q p : Kernel} {W G : ℕ → ℝ} {Q : Bool → ℝ}
  {A : Finset ℕ} {l t m : ℕ} {ds : List ℕ}

def fixedFee (l t : ℕ) : ℝ := 1 - lg 3 - t + (l:ℝ)*lg 3

def baseFee (l t m : ℕ) (W G : ℕ → ℝ) (p : Kernel) (Q : Bool → ℝ) (a : Item) :=
  fixedFee l t + lg (W (walk a.1 a.2) / W a.1) +
    edgeSum (fee p Q) a.1 a.2 + (-lg (G (rank a.2))) +
    ((turns l t a:ℝ) + 1) + ((rank a.2 + m - l : ℕ):ℝ) * lg 3

def reader (l t : ℕ) (A : Finset ℕ) (Q : Bool → ℝ) (ds : List ℕ) (a : Item) :=
  logD A (code l t) Q a.1 0 ds a.2

private theorem lg_reference {F : Item → ℝ} {a : Item} (hG : Prior G) (hf : 0 < F a) :
    lg (refMass l t m G F a) =
       lg 3 - 1 + lg (G (rank a.2)) - ((turns l t a:ℝ)+1) +
       (rank a.2:ℝ)*lg 3 - (l:ℝ)*lg 3 -
       ((rank a.2+m-l:ℕ):ℝ)*lg 3 + lg (F a) := by
  have hg := hG.pos (rank a.2)
  have hp : 0 < (3:ℝ) := by norm_num
  have hh : 0 < (2:ℝ) := by norm_num
  have h1 : lg 1 = 0 := by simp [lg]
  rw [refMass, lg_mul (by positivity) hf.ne', lg_mul (by positivity) (by positivity),
      lg_mul (by positivity) (by positivity), lg_mul (by positivity) hg.ne',
      lg_divide hp hh, lg_pow, lg_divide zero_lt_one hh, lg_divide (by positivity) (by positivity),
      lg_mul (by positivity) (by positivity)]
  simp only [lg_pow,lg_two,h1,Nat.cast_add,Nat.cast_one]
  ring

theorem split_info (h : Flow q W p) (hG : Prior G) (hQ : ∀ e, 0 < Q e) (hlen : ds.sum = t)
    {a : Item} (ha : a ∈ live l t A q) (hx : a.1%3 ≠ 0) :
    info l t m A q G (decode l t A Q ds) a =
    baseFee l t m W G p Q a + reader l t A Q ds a := by
  obtain ⟨hu,hw,ht⟩ := live_good h.toFair ha
  have hlen' := ht.trans hlen.symm
  have hA : 0 < (A.card:ℝ) :=
    by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨_,hu⟩)
  have hw' := h.product_pos hx hw
  have hy := h.pos _ (walk_unit hx hw)
  have hW := h.pos _ hx
  have hp : 0 < prob q a.1 a.2 := (mem_filter.mp ha).2.1
  have hD : 0 < decode l t A Q ds a := decode_pos hQ hu hlen'
  have hR : 0 < refMass l t m G (decode l t A Q ds) a := by
    have hh := hG.pos (rank a.2)
    unfold refMass
    positivity
  rw [info, lg_divide (live_mass ha) hR, lg_reference hG hD, lg_decode hQ hu hlen',
    QMass,lg_divide hp hA,h.path hx hw,lg_mul (by positivity) hw'.ne',
    lg_mul (by positivity) (by positivity),lg_pow,baseFee,← h.logFee hQ hx hw,
    fixedFee,reader]
  ring

theorem joint_split (h : Flow q W p) (hG : Prior G) (hQ : ∀ e, 0 < Q e) (hlen : ds.sum = t)
    (hx : ∀ x ∈ A, x%3 ≠ 0) :
    joint q A t (info l t m A q G (decode l t A Q ds)) =
    joint q A t (baseFee l t m W G p Q) + joint q A t (reader l t A Q ds) := by
  simp only [joint_live h.toFair l,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [split_info h hG hQ hlen ha (hx _ (live_good h.toFair ha).1),mul_add]

#print axioms split_info
#print axioms joint_split
end CollatzLocal.TritCube.Path.Fan
end
end
