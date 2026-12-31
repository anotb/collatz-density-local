module
public import D37DeltaWeightFive

/-! The decoder ledger at an arbitrary continuation bill. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Dual
open Finset Encodable _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Decode (State Move Path History)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

open Amber (level)

def basic (p : Config) := level p + p.B + 16
def billBits (p : Config) (n : ℕ) := basic p + n
def reduced (p : Config) (n : ℕ) : Config := {p with fee := billBits p n}

def GoodPrice (p : Config) (n : ℕ) (e : ℚ) : Prop :=
  2 ≤ n ∧ 1/2 ≤ limit p ∧ 0 ≤ e ∧ 2^33 ≤ e^33*2^(n-2)

def yieldAt (p : Config) (e : ℚ) : ℚ :=
  (p.Y:ℚ)/1000000 - Weight.premium p - limit p * e

theorem margin (p : Config) (n : ℕ) : level p + p.B + 32 + n ≤ billBits p n + 16 := by
  unfold billBits basic
  omega

variable {n : ℕ} {e : ℚ}
variable {p : Config} {g : Tables p} {x : ℕ} {l : Launch}
  {a : Bool} {v w u : Path} {B : Finset ℕ} {d : Batch} {A : Potential}
  {goal : ℕ → Prop} {P k M U L : ℕ}

theorem amount_limit (hl : Valid g x l) (hp : selected p) (hx : 0 < x)
    (old : Afford goal B p.m P k M U L) (bad : Miss (reduced p n) goal x P k M U L)
    (a : Bool) (hv : v ∈ g.P.all l.q 2) :
    amount g l B a v ^ 33 * 2^(1+(n)+p.B) ≤ 4*l.cost := by
  obtain ⟨s,⟨r⟩⟩ := g.prediction a
  let S := after g l B a v
  have h (w : Path) (hw : w ∈ S) := after_witness hl hp ((g.P.mem_all hl.ok _ _).mp hv).1 hw
  obtain ⟨T,j,free,pass,hit⟩ := Margin.choose_cover _ S a (fun w hw => (h w hw).2.2.2)
  have hq := (g.P.mem_all hl.ok _ _).mp hv
  obtain ⟨_,t,sc,pr,x₀,win,he⟩ := Margin.realize_stage r _ (State.finish_ok hq.2.1)
    S T (p.J-2) (amount g l B a v) le_rfl
    (fun w hw => (h w hw).1) (fun w hw => (h w hw).2.1)
    (fun w hw => (h w hw).2.2.1) hit
  have hn := amount_nonneg g l B a v
  have ha := Margin.event_cap sc pr win T (fun w hw => (pass w hw).1) _ _ hn he
  let c := l.u a ++ Margin.visible a v
  have he₁ := free_cap (D:=(billBits p n)) c j hx free old (fun w hw => (pass w hw).2.1)
    (fun w hw => (pass w hw).2.2.1) bad
  have h₀ : l.q.p ≤ ones c := by
    rw [show c = l.u a ++ Margin.visible a v from rfl,ones_append,hl.marks]
    exact (Margin.rank_low a l.q).trans (Nat.le_add_right _ _)
  have he₂ := Margin.single sc T _ c.length 0 (billBits p n + 16) (ones c) l.q.p (level p) p.B (n) hn ha
    (fun w hw => Amber.eligible_scale hp w h₀ (pass w hw).2.2.2) (rescale (i:=c.length) (t:=0) he₁) (margin p n)
  have eq : c.length = (l.u false).length + 2 := by
    unfold c
    rw [List.length_append,Margin.Run.visible_length,hq.1]
    cases a
    · rfl
    · rw [hl.same]
  refine he₂.trans_eq ?_
  rw [Nat.add_zero,eq,pow_add,Launch.cost]
  ring

theorem arm_limit (h : GoodPrice p n e) (hd : Allocation g x d) (hs : Measured A g x d)
    (hp : selected p) (hx : 0 < x) (old : Afford goal B p.m P k M U L)
    (bad : Miss (reduced p n) goal x P k M U L) (a : Bool) :
    2*(∑ i ∈ d.starts, (d.book i).rate g x *
      ∑ w ∈ hits (d.book i) g B a, g.P.invProb (d.book i).q w) ≤ limit p * e := by
  obtain ⟨h₂,hC,hE,hD⟩ := h
  have h : ∀ j ∈ slots g d, paid g d B a j ^ 33 * 2^(1+((n)-2)+(p.B+2)) ≤ bill d j := by
    intro j hj
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    simp only [paid,bill,unpair_encode]
    rw [show 1+((n)-2)+(p.B+2) = 1+(n)+p.B by omega]
    exact amount_limit (hd.good i hi) hp hx old bad a hv
  have avg := Margin.average (slots g d) (classes A g x d).mu (bill d) (paid g d B a)
    (limit p) (e) (p.B+2) ((n)-2) (slot_nonneg hd A)
    (fun _ _ => amount_nonneg ..) hC hE hD (bound_bill hd A) h
  rw [max_eq_left (bound_mass hs hp), sum_slots] at avg
  refine le_trans (le_of_eq ?_) avg
  apply congrArg (fun z : ℚ => 2*z)
  refine sum_congr rfl fun i hi => ?_
  simp only [classes,paid,unpair_encode]
  exact (arm_sum (hd.good _ hi) hp B a).symm

theorem arm_limits (h : GoodPrice p n e) (hd : Allocation g x d) (hs : Measured A g x d)
    (hp : selected p) (hx : 0 < x) (old : Afford goal B p.m P k M U L)
    (bad : Miss (reduced p n) goal x P k M U L) :
    (deck d g x B).sample.family.arms ≤ limit p * e := by
  have e₀ := arm_limit h hd hs hp hx old bad false
  have e₁ := arm_limit h hd hs hp hx old bad true
  let f (a : Bool) := ∑ i ∈ d.starts, (d.book i).rate g x *
    ∑ w ∈ hits (d.book i) g B a, g.P.invProb (d.book i).q w
  have hboth : f false + f true ≤ limit p * e := by
    change 2*f false ≤ _ at e₀
    change 2*f true ≤ _ at e₁
    linarith only [e₀,e₁]
  let E := deck d g x B
  change (∑ i ∈ E.starts, E.w i * (E.sample.avg (fun z => flag z.first) i +
    E.sample.avg (fun z => flag z.second) i)) ≤ _
  simpa only [Deck.sum_avg,mul_add,sum_add_distrib,f,Deck.avg,E,deck,Batch.deck,trace,Launch.trace,
    hits,sum_filter,flag,decide_eq_true_eq,mul_ite,mul_one,mul_zero] using hboth


variable {Y : Increment}

theorem recorded (ok : GoodPrice p n e) (hp : selected p) (hc : Centering g.P A Y) (R : One g.P Y)
    (hd : Allocation g x d) (hs : Measured A g x d)
    (hx : 0 < x) (old : Afford goal B p.m P k M U L)
    (bad : Miss (reduced p n) goal x P k M U L) :
    yieldAt p e ≤ (deck d g x B).sample.value := by
  let E := deck d g x B
  have hw : ∀ i ∈ E.starts, 0 ≤ E.w i := fun _ h => (hd.good _ h).weight
  have hz : E.sample.Physical := by
    apply Deck.sample_physical E hw
    · exact fun _ _ _ _ => g.P.inv_nonneg _ _
    · intro i hi w hw'
      have h := hd.good i hi
      exact trace_physical h ((g.P.mem_all h.ok _ _).mp hw').2.1 B
  have h₀ := Deck.credit E (fun i => (d.book i).offer g) _ hw hd.credit
    (fun i hi => (hd.good i hi).offer_bound B)
  have h₁ := Weight.clock_price hp hc R hd hs B
  have h₂ := arm_limits ok hd hs hp hx old bad
  have h₄ := Sample.keep hz
  change E.sample.family.clock ≤ _ at h₁
  change E.sample.family.arms ≤ _ at h₂
  unfold yieldAt
  exact (sub_le_sub (sub_le_sub h₀ h₁) h₂).trans h₄

#print axioms recorded
end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Dual
end
