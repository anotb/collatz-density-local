module
public import D37DeltaWeightTerms

/-! The same five upper bounds apply to failure of the stronger conclusion. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Blend
open Finset Encodable _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Decode (State Move Path History)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000


variable {p : Config} {g : Tables p} {x : ℕ} {l : Launch}
  {a : Bool} {v w u : Path} {B : Finset ℕ} {d : Batch} {A : Potential}
  {goal : ℕ → Prop} {P k M U L : ℕ}


def Confirm (goal : ℕ → Prop) : Prop :=
  ∀ p : Config, selected p → ∀ (B : Finset ℕ) (P k M U L : ℕ),
    Afford goal B p.m P k M U L → Account (post p) B (TestSet (reduced p) goal P k M U L)

set_option maxHeartbeats 800000

private theorem invoice {F : Finset ℕ} (hp : selected p) (v : ℕ → ℚ)
    (hv : ∀ r ∈ F, ∃ z : Family, Retained (post p) z (v r))
    (hu : p.adjust * (3 * (∑ r ∈ F, v r) / (2*3^p.n)) ≤
      525333/1000000 * (enlarged p.m B)^2) : Account (post p) B F := by
  refine account_of_enlarged (B':=F) (B:=B) (charges hp) v hv ?_
  rw [show (post p).adjust = p.adjust from rfl,
      show (post p).n = p.n from rfl,show (post p).m = p.m from rfl]
  exact hu

/-- Keep the ledger estimate independent of how one representative
and its batch were chosen in each residue class. -/
private theorem assembled {F : Finset ℕ} {f : ℕ → ℕ} {b : ℕ → Batch} {Y : Increment}
    (hp : selected p) (hc : Centering g.P A Y) (R : One g.P Y)
    (ep : Decode.PairBound g.P p.m B) (old : Afford goal B p.m P k M U L)
    (hi : Pool g F f b) (hm : ∀ r ∈ F, Measured A g (f r) (b r))
    (hs : ∀ r ∈ F, 0 < f r ∧ Miss (reduced p) goal (f r) P k M U L) :
    Account (post p) B F := by
  have upper := ledger_upper (B:=B) hi hp ep
  refine invoice (F:=F) (B:=B) hp (fun r => (ledger g B f b r).sample.value) ?_ upper
  intro r hr
  unfold ledger
  exact recorded (x:=f r) (d:=b r) hp hc R (hi.priced r hr) (hm r hr) (hs r hr).1 old (hs r hr).2

private theorem choose_roots (p : Config) (goal : ℕ → Prop) (P k M U L : ℕ) :
    ∃ f : ℕ → ℕ, ∀ r ∈ TestSet (reduced p) goal P k M U L,
      f r % 3^p.n = r ∧ ¬3 ∣ f r ∧ 0 < f r ∧ Miss (reduced p) goal (f r) P k M U L := by
  let F := TestSet (reduced p) goal P k M U L
  have roots : ∀ r : ℕ, ∃ y : ℕ, r ∈ F →
      y % 3^p.n = r ∧ ¬3 ∣ y ∧ 0 < y ∧ Miss (reduced p) goal y P k M U L := by
    intro r
    by_cases hr : r ∈ F
    · obtain ⟨y,hy,h₁,h₂,ho⟩ := (mem_filter.mp hr).2
      exact ⟨y,fun _ => ⟨hy,h₁,h₂,ho⟩⟩
    · exact ⟨1,fun hf => (hr hf).elim⟩
  exact ⟨fun r => (roots r).choose,fun r hr => (roots r).choose_spec hr⟩

theorem discharge (h : Conditions) (goal : ℕ → Prop) : Confirm goal := by
  intro p hp B P k M U L old
  obtain ⟨g,A,Y,turn,ht,hc,⟨R⟩,basis⟩ := h p hp
  have ep := turn B
  have start (x : ℕ) (hx : ¬ 3 ∣ x) :
      ∃ b : Batch, Allocation g x b ∧ Measured A g x b := by
    let r := x%3^11
    let z := x/3^11
    have e : x = r + 3^11*z := (Nat.mod_add_div x _).symm
    have hr : ¬ 3 ∣ r := by
      intro hd
      apply hx
      rw [e]
      exact Nat.dvd_add hd (dvd_mul_of_dvd_left (show (3:ℕ) ∣ 3^11 by decide) z)
    obtain ⟨u,b⟩ := basis r (Nat.mod_lt _ (by decide)) hr
    rw [e]
    exact ⟨Lift.extendBatch u z,b.allocation ht z,b.measure ht z⟩
  let F := TestSet (reduced p) goal P k M U L
  obtain ⟨f,sel⟩ := choose_roots p goal P k M U L
  have data : ∀ r : ℕ, ∃ d : Batch, r ∈ F → Allocation g (f r) d ∧ Measured A g (f r) d := by
    intro r
    by_cases hr : r ∈ F
    · obtain ⟨d,hd⟩ := start _ (sel r hr).2.1
      exact ⟨d,fun _ => hd⟩
    · obtain ⟨d,_⟩ := start 1 (by decide)
      exact ⟨d,fun hf => (hr hf).elim⟩
  let b := fun r => (data r).choose
  have hi : Pool g F f b :=
    ⟨fun r hr => (sel r hr).1,fun r hr => ((data r).choose_spec hr).1⟩
  exact assembled (F:=F) (f:=f) (b:=b) hp hc R ep old hi
    (fun r hr => ((data r).choose_spec hr).2) (fun r hr => (sel r hr).2.2)

theorem step_free {goal : ℕ → Prop} {p : Config} {P k M U L : ℕ} {f : ℚ}
    (h : Progress goal p.m P k M U L f) (s : Confirm goal) (hp : selected p) :
    Progress goal p.n (P+(billBits p)) (k+(p.n-p.m)) (M+p.m) (U+p.rise) (L+11) (Stage.next (post p) f) := by
  obtain ⟨B,hf,ho⟩ := h
  have c := charges hp
  refine ⟨TestSet (reduced p) goal P k M U L, ((s p hp B P k M U L ho).step c).trans ?_,
    afford_denied goal p.n (P+(billBits p)) (k+(p.n-p.m)) (M+p.m) (U+p.rise) (L+11)⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fraction_nonneg _ _) hf 2) c.multiplier.1


#print axioms discharge
#print axioms step_free
open AmberCredit (beginPrice)
def endPrice : ℚ := 829/(1000*2^762)
theorem aggregate :
    Stage.next (post p5) (Stage.next (post p4) (Stage.next (post p3) (Stage.next (post p2) (Stage.next (post p1) beginPrice)))) ≤ endPrice := by
  decide +kernel
set_option maxHeartbeats 6000000
theorem five {E : Finset ℕ} (hi : fraction 2091 E ≤ beginPrice)
    (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    ∃ B : Finset ℕ, fraction 8972 B ≤ endPrice ∧
      Afford (Target E) B 8972 19655 6881 20410 287 55 := by
  have s := discharge h (Target E)
  have h0 : Progress (Target E) 2091 0 0 0 0 0 beginPrice := ⟨E,hi,initial E⟩
  have h1 := step_free (p:=p1) h0 s (.inl rfl)
  have h2 := step_free (p:=p2) h1 s (.inr (.inl rfl))
  have h3 := step_free (p:=p3) h2 s (.inr (.inr (.inl rfl)))
  have h4 := step_free (p:=p4) h3 s (.inr (.inr (.inr (.inl rfl))))
  have h5 := step_free (p:=p5) h4 s (.inr (.inr (.inr (.inr rfl))))
  obtain ⟨B,hB,hg⟩ := h5
  exact ⟨B,hB.trans Blend.aggregate,hg⟩



#print axioms five
end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Blend
end
