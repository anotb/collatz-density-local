module

public import JointTerminal
import all WideEntry

/-!
# Shortening an existing receipt

The final list in a receipt retains an explicit upper bound on its
number of ones. Keep that bound through the grouping step and reuse the
same completion and density estimates.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.JointClock

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active
open Completion

set_option exponentiation.threshold 2500

structure Design where
  E : ℕ
  shift : ℕ
  low : 1959 ≤ E
  high : E ≤ 51999
  eq : 2*shift + E + 1 = 70380

variable {N t D : ℕ} {p : BWord} {c : Design}

noncomputable def horizon (c : Design) (N t : ℕ) : ℕ :=
  ⌈(crossingLevel N t + (c.E:ℝ) + 1) / clockGamma⌉₊

theorem le_wide (c : Design) (N t : ℕ) : horizon c N t ≤ Wide.horizon N t := by
  apply Nat.ceil_mono
  refine div_le_div_of_nonneg_right ?_ clockGamma_pos.le
  linarith only [show (c.E:ℝ) ≤ 51999 by exact_mod_cast c.high]

private theorem excess (h : Wide.First N t p) (hk : ones p + 1 ≤ horizon c N t)
    (hL : 0 ≤ crossingLevel N t) : 2 * ones p ≤ p.length + c.E := by
  have he := Nat.cast_nonneg (α := ℝ) c.E
  have hu : (horizon c N t : ℝ) < (crossingLevel N t + c.E + 1) / clockGamma + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hL,he]) clockGamma_pos.le)
  have hs : (ones p : ℝ) + 1 ≤ horizon c N t := by exact_mod_cast hk
  have hb := mul_lt_mul_of_pos_left (hs.trans_lt hu) clockGamma_pos
  simp only [mul_add, mul_div_cancel₀ _ clockGamma_pos.ne', mul_one] at hb
  have ha := h.lower
  rw [Yv, List.length_append, ones_append, show ones [true] = 1 by rfl] at ha
  simp only [List.length_singleton, Nat.cast_add, Nat.cast_one] at ha
  have hc : clockGamma < 1 := by linarith only [clockGamma_bounds.2]
  rw [clockGamma] at hc hb
  have h₀ : 2 * (ones p : ℝ) < p.length + c.E + 1 := by linarith only [ha,hb,hc]
  exact Nat.le_of_lt_succ (by exact_mod_cast h₀ : 2 * ones p < p.length + c.E + 1)

def Finished (c : Design) (N t : ℕ) (v : BWord) : Prop :=
  BValid (t : ℚ) v ∧ v.getLast? = some true ∧ (boff v : ℝ) ≤ 1 ∧
    (t : ℝ) < (bwt v : ℝ) * N ∧ (bwt v : ℝ) * N ≤ 2.5 * t ∧
    2 * (ones v : ℝ) - v.length ≤ (c.E : ℝ) - 1

private theorem finish (h : Wide.Entry N t p) (hprior : 2 * ones p ≤ p.length + c.E) (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) :
    ∃ S : Finset BWord, (573/4096 : ℝ) * canonical p ≤ ∑ v ∈ S, (bwt (p ++ v) : ℝ) ∧
      ∀ v ∈ S, Finished c N t (p ++ v) := by
  obtain ⟨S, hm, hs⟩ := supply h.source h.size.1 h.size.2
  refine ⟨S, ?_, ?_⟩
  · have hw (v : BWord) (hv : v ∈ S) := ticket_weight p (hs v hv).2.2.1 (hs v hv).2.2.2.2.1
    have hw' := sum_congr (s₁ := S) rfl hw
    rw [← mul_sum, ← mul_sum] at hw'
    have ha : (573 : ℝ) ≤ ∑ v ∈ S, (ticket v : ℝ) := by exact_mod_cast hm
    linarith only [hw', mul_le_mul_of_nonneg_left ha (canonical_pos p).le]
  intro v hv
  obtain ⟨hv', he, ho, _, hl, hc, h₁, h₂⟩ := hs v hv
  have hp : 0 < canonical p * N := lt_of_le_of_lt (by positivity) h.lower
  rw [le_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  have hw := congrArg (fun x : ℝ => x * N) (ticket_weight p ho hl)

  refine ⟨?_, ?_, h.off ht hN hl, by linarith only [hw, h₂], by linarith only [hw, h₁], ?_⟩
  · rw [BValid, bsrc_append, clockSrc_eq ht h.valid]
    exact hv'
  · exact List.getLast?_append_of_ne_nil p (by intro hz; simp [hz] at he) |>.trans he
  rw [ones_append, List.length_append]
  have hb : 2 * (ones p + ones v) ≤ p.length + v.length + (c.E - 1) := by
    have := c.low
    omega
  have hb' : 2 * ((ones p + ones v : ℕ) : ℝ) ≤ (↑(p.length + v.length : ℕ) : ℝ) + ((c.E - 1 : ℕ) : ℝ) :=
    by exact_mod_cast hb
  rw [Nat.cast_sub (by have := c.low; omega),Nat.cast_one] at hb'
  linarith only [hb']

private theorem assemble {A : Finset BWord} (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N)
    (ha : ∀ p ∈ A, Wide.First N t p ∧ ones p + 1 ≤ horizon c N t)
    (hm : 3 / 2 ^ 120 ≤ (573/4096 : ℝ) * ∑ p ∈ A, canonical p) :
    Visit c.E 120 N t := by
  classical
  have hp := Wide.first_free (A := A) (N := N) ht (fun p h => (ha p h).1)
  choose! S hs using fun p h => finish ((ha p h).1.entry ht hN)
    (excess (ha p h).1 (ha p h).2 (crossing_nonneg ht hN)) ht hN
  refine ⟨A.biUnion (fun p => (S p).image (fun v => p ++ v)), ?_, ?_⟩
  · rw [seed_prefix_sum hp]
    rw [mul_sum] at hm
    exact hm.trans (sum_le_sum fun p h => (hs p h).1)
  intro w hw
  obtain ⟨p, ha, hm⟩ := mem_biUnion.mp hw
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
  exact (hs p ha).2 v hv

private theorem extract {a b : ℕ} {M W : ℝ} (h : Wide.Receipt D N t a b M W) (hm : 0.00465 - 1 / 10 ^ 12 ≤ M)
    (hw : W ≤ 1029134.184) : ∃ (P : Finset CrossingIndex) (q : CrossingIndex → ℝ) (m : CrossingIndex → ℕ),
      (∀ i ∈ P, Wide.First N t i.1 ∧ ones (crossingWord i) ≤ b) ∧
      (∀ i ∈ P, q i ≤ crossingPrice i) ∧ Accounts D P q m (crossingSource t) := by
  classical
  obtain ⟨P,m,hp,ha,hb⟩ := h
  let R := P.filter fun w => BValid (t : ℚ) w
  have hex (w : BWord) (hr : w ∈ R) : ∃ i, crossingWord i = w ∧ Wide.First N t i.1 :=
    (hp w (mem_filter.mp hr).1).2.2.2 (mem_filter.mp hr).2
  choose! index hi using hex
  have inj : Set.InjOn index (R : Set BWord) := fun x hx y hy he =>
    (hi x hx).1.symm.trans ((congrArg crossingWord he).trans (hi y hy).1)
  have sum (F : ℕ → ℤ → ℝ) :
      (∑ i ∈ R.image index, crossingPrice i * F (m (crossingWord i)) (crossingSource t i)) =
        Active.scale * ∑ w ∈ P, rawTerm t w * F (m w) (bsrc w t).num := by
    have he : (∑ w ∈ R, rawTerm t w * F (m w) (bsrc w t).num) =
        ∑ w ∈ P, rawTerm t w * F (m w) (bsrc w t).num := by
      refine sum_subset (filter_subset _ _) fun w hu hn => ?_
      have hz : ¬ BValid (t : ℚ) w := fun h => hn (mem_filter.mpr ⟨hu,h⟩)
      simp [rawTerm,hz]
    rw [sum_image inj, ← he,mul_sum]
    refine sum_congr rfl fun w hr => ?_
    rw [crossingPrice,crossingSource,(hi w hr).1,rawTerm,ite_eq_left (mem_filter.mp hr).2,Active.scale,
      mul_assoc (3 * 2^65 : ℝ)]
  refine ⟨R.image index, crossingPrice, fun i => m (crossingWord i), ?_, fun _ _ => le_rfl,
    fun i _ => (crossingPrice_pos i).le, ?_, ?_, ?_⟩
  · intro i h
    obtain ⟨w,hr,rfl⟩ := mem_image.mp h
    exact ⟨(hi w hr).2, by rw [(hi w hr).1]; exact (hp w (mem_filter.mp hr).1).2.1⟩
  · intro i h
    obtain ⟨w,hr,rfl⟩ := mem_image.mp h
    rw [(hi w hr).1]
    exact (hp w (mem_filter.mp hr).1).2.2.1
  · rw [sum (fun d y => refDensity d (y : ResidueGroup d))]
    exact hm.trans ha
  intro f hf
  rw [sum (fun d y => proj d f (y : ResidueGroup D))]
  exact (hb f hf).trans (mul_le_mul_of_nonneg_right hw
    (by rw [residueAvg_def]; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => hf x)))

theorem receipt_visit {a : ℕ} {M W : ℝ}
    (h : Wide.Receipt D N t a (horizon c N t) M W)
    (hm : 0.00465 - 1 / 10 ^ 12 ≤ M) (hw : W ≤ 1029134.184)
    (ha : Approximation D) (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) : Visit c.E 120 N t := by
  obtain ⟨P,q,m,hp,hq,hb⟩ := extract h hm hw
  refine assemble (A := P.image Prod.fst) ht hN ?_ ?_
  · intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨(hp i hi).1, by rw [← Book.count_word]; exact (hp i hi).2⟩
  have hg := (hb.mass ha).trans (mul_le_mul_of_nonneg_right (grouped_price hq) (by norm_num))
  linarith only [hg]

#print axioms le_wide
#print axioms receipt_visit
end CollatzLocal.Narrow.Fourth.JointClock
end
