module
public import FanCertificate
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The bound applies to every lift outside a common finite exceptional set. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000

variable {q p : Kernel} {W G : ℕ → ℝ} {Q : Bool → ℝ}
  {B : Finset ℕ} {l t m k F d : ℕ} {C ε H R : ℝ}

def density (l : ℕ) (A : Finset ℕ) : ℝ := 3/2 * (A.card:ℝ) / 3^l

def failed (l t m k F : ℕ) (B : Finset ℕ) :=
  (range (3^l)).filter (fun z => ∃ x : ℕ, x%3 ≠ 0 ∧ x%3^l = z ∧ gain x t m k B ≤ 1/2^F)

theorem lift_failed (l t m k F : ℕ) (B : Finset ℕ) :
    ∃ A : Finset ℕ, A.card = (failed l t m k F B).card ∧
      (∀ x ∈ A, x%3 ≠ 0 ∧ gain x t m k B ≤ 1/2^F) ∧
      ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y := by
  let E := failed l t m k F B
  have h (z : ↥E) : ∃ x : ℕ, x%3 ≠ 0 ∧ x%3^l = z.val ∧ gain x t m k B ≤ 1/2^F :=
    (mem_filter.mp z.property).2
  let f : ↥E → ℕ := fun z => Classical.choose (h z)
  have hf (z : ↥E) : f z%3 ≠ 0 ∧ f z%3^l = z.val ∧ gain (f z) t m k B ≤ 1/2^F :=
    Classical.choose_spec (h z)
  have hu (z z' : ↥E) (hz : f z%3^l = f z'%3^l) : z = z' :=
    Subtype.ext ((hf z).2.1.symm.trans (hz.trans (hf z').2.1))
  refine ⟨E.attach.image f,?_,?_,?_⟩
  · rw [card_image_of_injective _ (fun a b he => hu a b (congrArg (fun x => x%3^l) he)),
      card_attach]
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact ⟨(hf z).1,(hf z).2.2⟩
  · intro x hx y hy he
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact congrArg f (hu z w (Nat.ModEq.cancel_left_of_coprime
      (((show Nat.Coprime 3 2 by decide).pow_left l).pow_right t)
      (show 2^t*f z ≡ 2^t*f w [MOD 3^l] from he)))

theorem Sheet.cover (h : Sheet m l t k F q p W G Q ε H)
    (hR : 0 ≤ R)
    (readerBound : ∀ A : Finset ℕ, A.Nonempty → (∀ x ∈ A, x%3 ≠ 0) →
      (∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y) →
      R < density l A → View l t A q Q C)
    (hB : density m B * 2^d ≤ 1)
    (slack : H + C < d - ((d:ℝ)+7)*ε - 3/(256*Real.log 2)) :
    ∃ E : Finset ℕ, E ⊆ range (3^l) ∧ density l E ≤ R ∧
      ∀ x, x%3 ≠ 0 → x%3^l ∉ E → 1/2^F < gain x t m k B := by
  refine ⟨failed l t m k F B,filter_subset _ _,?_,?_⟩
  · obtain ⟨A,hc,hs,hi⟩ := lift_failed l t m k F B
    by_contra! he
    have hh : R < density l A := by rw [density,hc]; exact he
    have hn : A.Nonempty := by
      by_contra h0
      rw [not_nonempty_iff_eq_empty.mp h0] at hh
      simp [density] at hh
      exact (not_lt_of_ge hR) hh
    have hx : ∀ x ∈ A, x%3 ≠ 0 := fun x ha => (hs x ha).1
    obtain ⟨x,ha,hg⟩ := h.win hn hx (readerBound A hn hx hi hh) hB slack
    exact (not_lt_of_ge (hs _ ha).2) hg
  · intro x hx he
    by_contra! hn
    exact he (mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),x,hx,rfl,hn⟩)

#print axioms Sheet.cover
#print axioms lift_failed
end CollatzLocal.TritCube.Path.Fan
end
end
