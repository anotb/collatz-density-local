module

public import Level.Count.Comparison.ActiveDefs
public import Level.Count.Forecast.ForecastClockDefs
public import Level.Count.Comparison.LateInput
public import Level.Five.FiltersLow

/-!
# Geometric words and stopped binary words

The two encodings are inverse when the binary word ends at a one.
At its full count, the low projection of a binary transfer gives
the exact indicator of its geometric address.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Active

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

theorem bexp_length (w : Word) : (bexp w).length = w.valSum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [bexp, List.length_append, List.length_replicate, List.length_cons, ih, Word.valSum_cons]
    have := a.pos
    omega

theorem bgeom_bexp (w : Word) : bgeom (bexp w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [bexp, bgeom, Sched.bgeomAux_replicate, bgeomAux_true]
    have := a.pos
    exact congrArg₂ List.cons (PNat.eq (by simp; omega)) ih

theorem ones_bexp (w : Word) : ones (bexp w) = w.length := by
  rw [← length_bgeom, bgeom_bexp]

theorem last_bexp {w : Word} (hw : 0 < w.length) :
    (bexp w).getLast? = some true := by
  induction w with
  | nil => exact (Nat.lt_irrefl _ hw).elim
  | cons a w ih =>
    rw [bexp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rcases Nat.eq_zero_or_pos w.length with he | hp
    · rw [List.length_eq_zero_iff.mp he]
      rfl
    have hn : bexp w ≠ [] := List.ne_nil_of_length_pos (hp.trans_le (Sched.length_le_length_bexp w))
    exact (List.getLast?_append_of_ne_nil [true] hn).trans (ih hp)

private theorem bexp_aux (c : ℕ) {v : BWord} (hv : v.getLast? = some true) :
    bexp (bgeomAux c v) = List.replicate c false ++ v := by
  induction v generalizing c with
  | nil => simp at hv
  | cons b v ih =>
    cases b with
    | false =>
      have hl : v.getLast? = some true := by
        cases v with
        | nil => simp at hv
        | cons => rwa [List.getLast?_cons_cons] at hv
      rw [bgeomAux_false, ih _ hl, List.replicate_add, List.append_assoc]
      rfl
    | true =>
      rw [bgeomAux_true, bexp, Nat.succPNat_coe, Nat.succ_sub_one]
      have he : bexp (bgeomAux 0 v) = v := by
        cases v with
        | nil => rfl
        | cons =>
          rw [List.getLast?_cons_cons] at hv
          simpa using ih 0 hv
      rw [he]

theorem bexp_bgeom {v : BWord} (hv : v.getLast? = some true) : bexp (bgeom v) = v := by
  simpa [bgeom] using bexp_aux 0 hv

theorem valSum_bgeom {v : BWord} (hv : v.getLast? = some true) :
    (bgeom v).valSum = v.length := by
  rw [← bexp_length, bexp_bgeom hv]

theorem head_bgeom (q : ℕ) (v : BWord) :
    dyadicRed q ⟨off (bgeom v), off_mem_dyadicRationals _⟩ = headResidue q v := by
  have he : (⟨off (bgeom v), off_mem_dyadicRationals _⟩ : dyadicRationals) =
      ⟨boff v, boff_mem_dyadic v⟩ := Subtype.ext (boff_eq_off_bgeom v).symm
  rw [he]
  rfl

theorem rawTerm_head {q : ℕ} {v : BWord} (h : ones v = q) (z : ℤ) :
    rawTerm z v = 3 ^ q *
      (if headResidue q v = (z : ResidueGroup q) then ((2 : ℝ)^v.length)⁻¹ else 0) := by
  have hq : 0 + ones v ≤ q := by omega
  have he : bT q 0 v (fun _ => 1) (z : ResidueGroup q) = rawTerm z v := by
    simpa only [rawTerm,mul_one] using bT_intCast hq (fun _ => 1) z
  rw [← he, ← proj_bT_of_le hq, proj_bT_low h.ge hq, residueReduction_intCast,
    residueAvg_const, mul_one]
  by_cases hx : headResidue q v = (z : ResidueGroup q)
  · rw [ite_eq_left hx.symm, ite_eq_left hx]
  · rw [ite_eq_right (Ne.symm hx), ite_eq_right hx, mul_zero]

theorem bvalid_iff_head {q : ℕ} {v : BWord} (h : ones v = q) (z : ℤ) :
    BValid (z : ℚ) v ↔ headResidue q v = (z : ResidueGroup q) := by
  have he := rawTerm_head h z
  unfold rawTerm at he
  constructor
  · intro hv
    by_contra hn
    rw [ite_eq_left hv, ite_eq_right hn, mul_zero] at he
    exact (Rat.cast_pos.mpr (bwt_pos v) : (0 : ℝ) < bwt v).ne' he
  · intro heq
    by_contra hn
    rw [ite_eq_right hn, ite_eq_left heq] at he
    exact (by positivity : 0 < (3:ℝ)^q * ((2:ℝ)^v.length)⁻¹).ne he

end CollatzLocal.Narrow.Active
end

/-!
# The marked forecast as a finite sum of valid binary words

The clock window bounds the length of every contributing geometric
word after expansion. The support can therefore be enumerated by
binary words ending at the prescribed one.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Active

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {q S K : ℕ} {v : BWord}

def central (q K S : ℕ) : Finset BWord :=
  (wordsUpTo (2 * K + 170000)).filter fun v =>
    ones v = q ∧ v.getLast? = some true ∧
    2 * K ≤ S + v.length + 70380 ∧ S + v.length ≤ 2 * K + 170000

theorem central_eq_lateCentral (S : ℕ) : central 38539885 249848476 S = lateCentral S :=
  rfl

theorem mem_central :
    v ∈ central q K S ↔ ones v = q ∧ v.getLast? = some true ∧
      2 * K ≤ S + v.length + 70380 ∧ S + v.length ≤ 2 * K + 170000 := by
  rw [central,mem_filter,mem_wordsUpTo]
  exact ⟨And.right,fun h => ⟨by omega,h⟩⟩

private theorem window_aux (hq : 0 < q) (K S : ℕ) (z : ℤ) (V : Finset BWord)
    (hV : ∀ v, v ∈ V ↔ ones v = q ∧ v.getLast? = some true ∧
      2 * K ≤ S + v.length + 70380 ∧ S + v.length ≤ 2 * K + 170000) :
    suffixLaw q S (clockWindow K) (z : ResidueGroup q) =
      ∑ v ∈ V, rawTerm z v := by
  let f := fun w : {w // w ∈ V} =>
    (⟨bgeom w.1,(length_bgeom w.1).trans ((hV _).mp w.2).1⟩ : {w : Word | w.length = q})
  have hf : Function.Injective f := by
    intro a b he
    have hh : bgeom a.1 = bgeom b.1 := congrArg Subtype.val he
    exact Subtype.ext ((bexp_bgeom ((hV _).mp a.2).2.1).symm.trans
      ((congrArg bexp hh).trans (bexp_bgeom ((hV _).mp b.2).2.1)))
  rw [suffixLaw,tsum_eq_sum (s := V.attach.image f)]
  · rw [sum_image hf.injOn,mul_sum,← sum_attach V (rawTerm z)]
    refine sum_congr rfl fun w _ => ?_
    obtain ⟨ho,hl,ht,hu⟩ := (hV _).mp w.2
    simp only [f,head_bgeom,valSum_bgeom hl,clockWindow,ite_eq_left (And.intro ht hu),
      mul_one,rawTerm_head ho z]
  intro w hw
  have he : ¬(2 * K ≤ S + w.1.valSum + 70380 ∧ S + w.1.valSum ≤ 2 * K + 170000) := by
    intro hm
    have ht : w.1.length = q := w.2
    have hv : bexp w.1 ∈ V := by
      rw [hV,ones_bexp,bexp_length]
      exact ⟨ht,last_bexp (hq.trans_eq ht.symm),hm⟩
    exact hw (mem_image.mpr ⟨⟨bexp w.1,hv⟩,mem_attach _ _,Subtype.ext (bgeom_bexp w.1)⟩)
  rw [clockWindow,ite_eq_right he,mul_zero]

theorem suffixLaw_window (hq : 0 < q) (K S : ℕ) (z : ℤ) :
    suffixLaw q S (clockWindow K) (z : ResidueGroup q) =
      ∑ v ∈ central q K S, rawTerm z v :=
  window_aux hq K S z (central q K S) fun v =>
    mem_central (q := q) (K := K) (S := S) (v := v)

theorem append_window (hq : 0 < q) (K t : ℕ) (u : BWord) :
    rawTerm t u * suffixLaw q u.length (clockWindow K) ((bsrc u t).num : ResidueGroup q) =
      ∑ v ∈ central q K u.length, rawTerm t (u ++ v) := by
  rw [suffixLaw_window hq,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [rawTerm_append]
  by_cases hv : BValid (t : ℚ) u
  · rw [(Rat.den_eq_one_iff _).mp hv]
  · simp [rawTerm,hv]

theorem mark_window {j : ℕ} (hq : 0 < curQ j) (K t : ℕ)
    (A : Finset BWord) (α : BWord → ℝ) :
    mark A α t j (clockWindow K) =
      ∑ u ∈ family A j, scale * α u * ∑ v ∈ central (curQ j) K u.length, rawTerm t (u ++ v) := by
  refine sum_congr rfl fun u _ => ?_
  rw [mul_assoc (scale * α u),append_window hq]

end CollatzLocal.Narrow.Active
end
