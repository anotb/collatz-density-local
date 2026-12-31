module
public import D37DeltaPathPrice
public import D37DeltaWeightTime

/-! Use conditional clock costs in the two visible families. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Blend
open Finset Encodable _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Decode (State Move Path History)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

open Amber (level)
def count (p : Config) : ℕ := if p.n=2808 then 160 else if p.n=3762 then 133 else if p.n=5030 then 114 else if p.n=6719 then 94 else 76
def unit (p : Config) : ℚ := ((if p.n=2808 then 723993830 else if p.n=3762 then 1276533258 else if p.n=5030 then 1902621652 else if p.n=6719 then 2895975319 else 4226618365 : ℕ) : ℚ) / 10^10
def billBits (p : Config) := level p + p.B + 16 + count p
def reduced (p : Config) : Config := {p with fee := billBits p}

theorem data {p : Config} (hp : selected p) :
    2 ≤ count p ∧ 1/2 ≤ limit p ∧ 0 ≤ unit p ∧ 2^33 ≤ unit p^33*2^(count p-2) := by
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem margin (p : Config) : level p + p.B + 32 + count p ≤ billBits p + 16 := by
  unfold billBits
  omega

def post (p : Config) : Config :=
  {p with H := Weight.premium p + limit p * unit p - (p.C:ℚ)/1000000 * p.E
          q := (((if p.n=2808 then 1351332716 else if p.n=3762 then 1570100452 else if p.n=5030 then 2066178336 else if p.n=6719 then 2789823530 else 3694917171 : ℕ) : ℚ) / 10^9)}
theorem charges {p : Config} (hp : selected p) : Checks (post p) := by
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> constructor <;> decide +kernel

variable {p : Config} {g : Tables p} {x : ℕ} {l : Launch}
  {a : Bool} {v w u : Path} {B : Finset ℕ} {d : Batch} {A : Potential}
  {goal : ℕ → Prop} {P k M U L : ℕ}

theorem amount_limit (hl : Valid g x l) (hp : selected p) (hx : 0 < x)
    (old : Afford goal B p.m P k M U L) (bad : Miss (reduced p) goal x P k M U L)
    (a : Bool) (hv : v ∈ g.P.all l.q 2) :
    amount g l B a v ^ 33 * 2^(1+(count p)+p.B) ≤ 4*l.cost := by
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
  have he₁ := free_cap (D:=(billBits p)) c j hx free old (fun w hw => (pass w hw).2.1)
    (fun w hw => (pass w hw).2.2.1) bad
  have h₀ : l.q.p ≤ ones c := by
    rw [show c = l.u a ++ Margin.visible a v from rfl,ones_append,hl.marks]
    exact (Margin.rank_low a l.q).trans (Nat.le_add_right _ _)
  have he₂ := Margin.single sc T _ c.length 0 (billBits p + 16) (ones c) l.q.p (level p) p.B (count p) hn ha
    (fun w hw => Amber.eligible_scale hp w h₀ (pass w hw).2.2.2) (rescale (i:=c.length) (t:=0) he₁) (margin p)
  have eq : c.length = (l.u false).length + 2 := by
    unfold c
    rw [List.length_append,Margin.Run.visible_length,hq.1]
    cases a
    · rfl
    · rw [hl.same]
  refine he₂.trans_eq ?_
  rw [Nat.add_zero,eq,pow_add,Launch.cost]
  ring

theorem arm_limit (hd : Allocation g x d) (hs : Measured A g x d)
    (hp : selected p) (hx : 0 < x) (old : Afford goal B p.m P k M U L)
    (bad : Miss (reduced p) goal x P k M U L) (a : Bool) :
    2*(∑ i ∈ d.starts, (d.book i).rate g x *
      ∑ w ∈ hits (d.book i) g B a, g.P.invProb (d.book i).q w) ≤ limit p * unit p := by
  obtain ⟨h₂,hC,hE,hD⟩ := data hp
  have h : ∀ j ∈ slots g d, paid g d B a j ^ 33 * 2^(1+((count p)-2)+(p.B+2)) ≤ bill d j := by
    intro j hj
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    simp only [paid,bill,unpair_encode]
    rw [show 1+((count p)-2)+(p.B+2) = 1+(count p)+p.B by omega]
    exact amount_limit (hd.good i hi) hp hx old bad a hv
  have e := Margin.average (slots g d) (classes A g x d).mu (bill d) (paid g d B a)
    (limit p) (unit p) (p.B+2) ((count p)-2) (slot_nonneg hd A)
    (fun _ _ => amount_nonneg ..) hC hE hD (bound_bill hd A) h
  rw [max_eq_left (bound_mass hs hp), sum_slots] at e
  refine le_trans (le_of_eq ?_) e
  apply congrArg (fun z : ℚ => 2*z)
  refine sum_congr rfl fun i hi => ?_
  simp only [classes,paid,unpair_encode]
  exact (arm_sum (hd.good _ hi) hp B a).symm

theorem arm_limits (hd : Allocation g x d) (hs : Measured A g x d)
    (hp : selected p) (hx : 0 < x) (old : Afford goal B p.m P k M U L)
    (bad : Miss (reduced p) goal x P k M U L) :
    (deck d g x B).sample.family.arms ≤ limit p * unit p := by
  have e₀ := arm_limit hd hs hp hx old bad false
  have e₁ := arm_limit hd hs hp hx old bad true
  let f (a : Bool) := ∑ i ∈ d.starts, (d.book i).rate g x *
    ∑ w ∈ hits (d.book i) g B a, g.P.invProb (d.book i).q w
  have e : f false + f true ≤ limit p * unit p := by
    change 2*f false ≤ _ at e₀
    change 2*f true ≤ _ at e₁
    linarith only [e₀,e₁]
  let E := deck d g x B
  change (∑ i ∈ E.starts, E.w i * (E.sample.avg (fun z => flag z.first) i +
    E.sample.avg (fun z => flag z.second) i)) ≤ _
  simpa only [Deck.sum_avg,mul_add,sum_add_distrib,f,Deck.avg,E,deck,Batch.deck,trace,Launch.trace,
    hits,sum_filter,flag,decide_eq_true_eq,mul_ite,mul_one,mul_zero] using e


variable {Y : Increment}

theorem recorded (hp : selected p) (hc : Centering g.P A Y) (R : One g.P Y)
    (hd : Allocation g x d) (hs : Measured A g x d)
    (hx : 0 < x) (old : Afford goal B p.m P k M U L)
    (bad : Miss (reduced p) goal x P k M U L) :
    ∃ t : Family, Retained (post p) t (deck d g x B).sample.value := by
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
  have h₂ := arm_limits hd hs hp hx old bad
  have h₄ := Sample.keep hz
  change E.sample.family.clock ≤ _ at h₁
  change E.sample.family.arms ≤ _ at h₂
  let a := Weight.premium p - (post p).H
  refine ⟨combined E.sample.family a,?_,?_,?_,?_⟩
  · simpa only [post,combined,Family.credit,sum_singleton,one_mul] using h₀
  · simp only [combined,Family.clock,sum_singleton,one_mul]
    unfold Family.clock at h₁
    unfold a; linarith only [h₁]
  · simp only [combined,Family.arms,sum_singleton,one_mul,add_zero]
    unfold Family.arms at h₂
    simp only [a,post]; linarith only [h₂]
  · change _ ≤ E.sample.value
    simp only [combined,Family.credit,Family.clock,Family.arms,sum_singleton,one_mul,add_zero]
    unfold Family.credit Family.clock Family.arms at h₄
    linarith only [h₄]



#print axioms recorded
end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate.Code.Blend
end
