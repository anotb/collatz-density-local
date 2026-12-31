module
public import D37DeltaGate

/-! The winning cylinders stay disjoint when the older continuations are attached. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code
open Finset Encodable _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Decode (State Move Path History)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def Coded (goal : ℕ → Prop) (x P k M U L : ℕ) : Prop :=
  ∃ W : Finset BWord, 1 ≤ (2:ℚ)^P * ∑ w ∈ W, bwt w ∧
    Free W ∧ ∀ w ∈ W, Fits goal x k M U L w

def Afford (goal : ℕ → Prop) (B : Finset ℕ) (m P k M U L : ℕ) : Prop :=
  ∀ x : ℕ, x % 3^m ∉ B → ¬ 3 ∣ x → 0 < x → Coded goal x P k M U L

def Miss (p : Config) (goal : ℕ → Prop) (x P k M U L : ℕ) : Prop :=
  ¬ Coded goal x (P+p.fee) (k+(p.n-p.m)) (M+p.m) (U+p.rise) (L+11)

theorem initial (E : Finset ℕ) : Afford (Target E) E 2091 0 0 0 0 0 := by
  intro x he hx hp
  refine ⟨{[]}, by simp, ?_, ?_⟩
  · intro u hu v hv _
    exact (mem_singleton.mp hu).trans (mem_singleton.mp hv).symm
  intro w hw
  obtain rfl := mem_singleton.mp hw
  have hs : clockSrc x [] = x := by simp [clockSrc, bsrc]
  exact ⟨by simp [BValid,bsrc], hs.symm ▸ (show Target E x from ⟨he,hx,hp⟩),
    by simp, by simp, by simp⟩

theorem concat {S : Finset BWord} {T : BWord → Finset BWord}
    (u : BWord) (j : BWord → ℕ) (hs : Free S) (ht : ∀ w ∈ S, Free (T w)) :
    Free ((S.sigma T).image (long u j)) := by
  intro x hx y hy pre
  obtain ⟨⟨w,v⟩,hw,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨w',v'⟩,hw',rfl⟩ := mem_image.mp hy
  obtain ⟨hw,hv⟩ := mem_sigma.mp hw
  obtain ⟨hw',hv'⟩ := mem_sigma.mp hw'
  obtain ⟨t,he⟩ := pre
  change (u ++ (w ++ (doubles (j w) ++ v))) ++ t =
      u ++ (w' ++ (doubles (j w') ++ v')) at he
  rw [List.append_assoc,List.append_assoc w] at he
  have h := List.append_cancel_left he
  have eq : w=w' := by
    have a : w <+: w ++ ((doubles (j w) ++ v) ++ t) := ⟨_,rfl⟩
    have b : w' <+: w ++ ((doubles (j w) ++ v) ++ t) := ⟨_,h.symm⟩
    rcases List.prefix_or_prefix_of_prefix a b with e|e
    · exact hs _ hw _ hw' e
    · exact (hs _ hw' _ hw e).symm
  subst w'
  have h' := List.append_cancel_left h
  rw [List.append_assoc] at h'
  have e : v = v' := ht w hw _ hv _ hv' ⟨t,List.append_cancel_left h'⟩
  subst v'
  rfl

def denied (goal : ℕ → Prop) (m P k M U L : ℕ) : Finset ℕ :=
  (range (3^m)).filter fun r => ∃ x : ℕ, x % 3^m = r ∧ ¬ 3 ∣ x ∧ 0 < x ∧
    ¬ Coded goal x P k M U L

theorem afford_denied (goal : ℕ → Prop) (m P k M U L : ℕ) :
    Afford goal (denied goal m P k M U L) m P k M U L := by
  intro x hx hu hp
  by_contra he
  apply hx
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), x,rfl,hu,hp,he⟩

def TestSet (p : Config) (goal : ℕ → Prop) (P k M U L : ℕ) : Finset ℕ :=
  denied goal p.n (P+p.fee) (k+(p.n-p.m)) (M+p.m) (U+p.rise) (L+11)

def Progress (goal : ℕ → Prop) (m P k M U L : ℕ) (f : ℚ) : Prop :=
  ∃ B : Finset ℕ, fraction m B ≤ f ∧ Afford goal B m P k M U L

section Price
variable {goal : ℕ → Prop} {x P k M U L D : ℕ}
variable {k' M' U' L' : ℕ}

private theorem debit {T : Finset BWord} {w : BWord} {j : BWord → ℕ}
    (hj : j w ≤ 1) (ht : 1 ≤ (2:ℚ)^P * ∑ v ∈ T, bwt v) (u : BWord) :
    (3:ℚ)^ones u * bwt w ≤
      2^(u.length+1) * 2^P * ∑ v ∈ T, bwt (long u j ⟨w,v⟩) := by
  have hz : (1:ℚ) ≤ 2^1 * (1/2^(j w)) := by
    rw [← mul_div_assoc, mul_one, one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hj
  simp only [long,bwt_append,doubles_weight,← mul_sum]
  rw [← bwt_mul_two_pow u,pow_add]
  have hm := one_le_mul_of_one_le_of_one_le ht hz
  calc
    _ ≤ bwt u*2^u.length*bwt w *
          ((2^P*(∑ v ∈ T, bwt v))*(2^1*(1/2^(j w)))) :=
      le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg (bwt_pos u).le (by positivity)) (bwt_pos w).le) hm
    _ = _ := by ring

/-- Sum over a prefix-free collection, charging one continuation family for
each visible prefix. The chosen zero suffix may depend on that prefix. -/
theorem free_cap {S : Finset BWord} {B : Finset ℕ}
    (u : BWord) (j : BWord → ℕ)
    (hx : 0 < x) (hs : Free S)
    (ho : Afford goal B M' P k M U L)
    (hj : ∀ w ∈ S, j w ≤ 1)
    (hp : ∀ w ∈ S, Fits (admissible B M') x k' M' U' L' (u ++ (w ++ doubles (j w))))
    (hf : ¬ Coded goal x (P+D) (k+k') (M+M') (U+U') (L+L')) :
    (2:ℚ)^D * 3^ones u * (∑ w ∈ S, bwt w) ≤ 2^(u.length+1) := by
  classical
  have chooseT : ∀ w, ∃ T : Finset BWord, w ∈ S →
      1 ≤ (2:ℚ)^P * ∑ v ∈ T, bwt v ∧
        Free T ∧ ∀ v ∈ T, Fits goal x (k+k') (M+M') (U+U') (L+L') (long u j ⟨w,v⟩) := by
    intro w
    by_cases hw : w ∈ S
    · have hh := hp w hw
      obtain ⟨hb,hu,hpos⟩ := hh.2.1
      obtain ⟨T,hT,hfT,hW⟩ := ho _ hb hu hpos
      refine ⟨T,fun _ => ⟨hT,hfT,?_⟩⟩
      intro v hv
      simpa only [long,List.append_assoc] using fits_append hx hh
        (show Fits goal _ k M U L v from hW v hv)
    · exact ⟨∅,fun a => (hw a).elim⟩
  let T := fun w => (chooseT w).choose
  have hh := fun w hw => (chooseT w).choose_spec hw
  let W := (S.sigma T).image (long u j)
  have hc : (2:ℚ)^(P+D)*(∑ v ∈ W, bwt v) < 1 := by
    apply lt_of_not_ge
    intro ha
    apply hf
    refine ⟨W,ha,concat u j hs (fun w hw => (hh w hw).2.1),?_⟩
    intro t ht
    obtain ⟨⟨w,v⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hw,hv⟩ := mem_sigma.mp h
    exact (hh w hw).2.2 v hv
  have hw : (3:ℚ)^ones u * (∑ w ∈ S, bwt w) ≤
      2^(u.length+1) * 2^P * ∑ v ∈ W, bwt v := by
    unfold W
    rw [sum_image (free_inj u j hs),sum_sigma,mul_sum,mul_sum]
    exact sum_le_sum (fun w h => debit (hj w h) (hh w h).1 u)
  calc
    _ = (2:ℚ)^D * (3^ones u * (∑ w ∈ S, bwt w)) := mul_assoc _ _ _
    _ ≤ 2^D * (2^(u.length+1) * 2^P * ∑ v ∈ W, bwt v) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 2^(u.length+1) * (2^(P+D)*(∑ v ∈ W, bwt v)) := by rw [pow_add 2 P]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hc.le


end Price
#print axioms concat
#print axioms free_cap
end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code
end
