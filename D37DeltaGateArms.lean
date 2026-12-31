module
public import D37DeltaGatePrice

/-! Each qualifying witness ends with zero or one doubling. Both visible charges use the same time guard and predictor as the Amber comparison. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate
open Finset Encodable _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Decode (State Move Path History)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

open Amber (count unit level post)
variable {p : Config} {g : Tables p} {x : ℕ} {l : Launch}
  {a : Bool} {v w u : Path} {B : Finset ℕ} {d : Batch} {A : Potential}
  {goal : ℕ → Prop} {P k M U L : ℕ}

def part (g : Tables p) (l : Launch) (B : Finset ℕ) (a : Bool) (v : Path) : Finset Path :=
  (hits l g B a).filter fun w => w.take 2 = v

def after (g : Tables p) (l : Launch) (B : Finset ℕ) (a : Bool) (v : Path) : Finset Path :=
  (part g l B a v).image fun w => w.drop 2

def amount (g : Tables p) (l : Launch) (B : Finset ℕ) (a : Bool) (v : Path) : ℚ :=
  ∑ w ∈ after g l B a v, g.P.invProb (l.q.finish v) w

theorem amount_nonneg (g : Tables p) (l : Launch) (B : Finset ℕ) (a : Bool) (v : Path) :
    0 ≤ amount g l B a v := sum_nonneg fun _ _ => g.P.inv_nonneg _ _

theorem part_append (hw : w ∈ part g l B a v) : v ++ w.drop 2 = w := by
  rw [← (mem_filter.mp hw).2,List.take_append_drop]

theorem part_split (g : Tables p) (l : Launch) (B : Finset ℕ) (a : Bool) (v : Path) :
    (∑ w ∈ part g l B a v, g.P.invProb l.q w) = g.P.invProb l.q v * amount g l B a v := by
  have hi : Set.InjOn (fun w : Path => w.drop 2) (↑(part g l B a v) : Set Path) := by
    intro x hx y hy e
    exact (part_append hx).symm.trans ((congrArg (List.append v) e).trans (part_append hy))
  unfold amount after
  rw [sum_image hi,mul_sum]
  exact sum_congr rfl fun w hw => by rw [← g.P.inv_append,part_append hw]

def FitsShort (p : Config) (B : Finset ℕ) (x : ℕ) (u : BWord) (p₀ : ℕ)
    (w : BWord) (j : ℕ) : Prop :=
  0 < w.length ∧ j ≤ 1 ∧
  Fits (admissible B p.m) x (p.n-p.m) p.m p.rise 11 (u ++ (w ++ doubles j)) ∧
  (3:ℚ)^p₀ ≤ 3^p.m * 2^3 * 3^ones u * bwt w


theorem transfer {j p₀ : ℕ} {c : BWord}
    (he : Margin.Qualifies p B x c p₀ (Margin.visible a (v++u)) j)
    (h₂ : v.length = 2) (hu : 0 < u.length) (hj : j ≤ 1) :
    FitsShort p B x (c++Margin.visible a v) p₀ (Margin.visible a u) j := by
  have h := Amber.transfer he h₂ hu
  exact ⟨h.1,hj,h.2.2⟩

theorem after_witness (hl : Valid g x l) (hp : selected p) (h₂ : v.length = 2) (hw : w ∈ after g l B a v) :
    w.length = p.J-2 ∧ (l.q.finish v).valid w ∧ 0 < g.P.invProb (l.q.finish v) w ∧
      ∃ e j, e <+: Margin.visible a w ∧
        FitsShort p B x (l.u a ++ Margin.visible a v) l.q.p e j := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  obtain ⟨hit,he⟩ := mem_filter.mp hz
  obtain ⟨hm,ht⟩ := mem_filter.mp hit
  obtain ⟨hj,hv,hh⟩ := (g.P.mem_all hl.ok _ _).mp hm
  have hv' : l.q.valid (v++z.drop 2) := by rw [part_append hz]; exact hv
  have hh' : 0 < g.P.invProb l.q v * g.P.invProb (l.q.finish v) (z.drop 2) := by
    rw [← g.P.inv_append,part_append hz];exact hh
  refine ⟨by rw [List.length_drop,hj],drop_valid hv',
    pos_of_mul_pos_right hh' (g.P.inv_nonneg _ _),?_⟩
  obtain ⟨u,j,hu,hj₀,hc⟩ := short_cross hl hp hm ht
  have hq := Margin.qualifies_of_cross p B l.q a x (l.u a) l.t
    (hl.mask _) (hl.marks _) hl.count (hl.cheap _) hl.time u j
    (Margin.valid_prefix hv hu) hc
  have hl' := length_large hp hc.2.2.1
  have hhead : v ++ u.drop 2 = u := by
    have ht : u.take 2 = z.take 2 := by
      obtain ⟨r,hr⟩ := hu
      rw [←hr,List.take_append_of_le_length hl'.le]
    rw [←he,←ht,List.take_append_drop]
  have hpre : u.drop 2 <+: z.drop 2 := by
    obtain ⟨r,hr⟩ := hu
    refine ⟨r,?_⟩
    exact List.append_cancel_left (as:=v)
      (by rw [part_append hz,← List.append_assoc,hhead,hr])
  refine ⟨_,j,Margin.visible_prefix _ hpre, transfer ?_ h₂ (by rw [List.length_drop];omega) hj₀⟩
  rwa [hhead]

theorem amount_cost (hl : Valid g x l) (hp : selected p) (hx : 0 < x)
    (old : Except goal B p.m P k M U L) (bad : Offends (reduced p) goal x P k M U L)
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
  have he₁ := short_cap (D:=(billBits p)) c j hx free old (fun w hw => (pass w hw).2.1)
    (fun w hw => (pass w hw).2.2.1) bad
  have h₀ : l.q.p ≤ ones c := by
    rw [show c = l.u a ++ Margin.visible a v from rfl,ones_append,hl.marks]
    exact (Margin.rank_low a l.q).trans (Nat.le_add_right _ _)
  have he₂ := Margin.single sc T _ c.length 0 (billBits p + 16) (ones c) l.q.p (level p) p.B (count p) hn ha
    (fun w hw => Amber.eligible_scale hp w h₀ (pass w hw).2.2.2) (rescale (i:=c.length) (t:=0) he₁) (fee_eq p).symm.le
  have eq : c.length = (l.u false).length + 2 := by
    unfold c
    rw [List.length_append,Margin.Run.visible_length,hq.1]
    cases a
    · rfl
    · rw [hl.same]
  refine he₂.trans_eq ?_
  rw [Nat.add_zero,eq,pow_add,Launch.cost]
  ring

def paid (g : Tables p) (d : Batch) (B : Finset ℕ) (a : Bool) (j : ℕ) : ℚ :=
  amount g (d.book (unpair j).1) B a (unpair j).2

theorem arm_sum (hl : Valid g x l) (hp : selected p) (B : Finset ℕ) (a : Bool) :
    (∑ v ∈ g.P.all l.q 2, masses g x l v * amount g l B a v) =
      l.rate g x * ∑ w ∈ hits l g B a, g.P.invProb l.q w := by
  have hall : ∀ w ∈ hits l g B a, w.take 2 ∈ g.P.all l.q 2 :=
    fun _ h => first_two hl.ok hp (mem_filter.mp h).1
  rw [← sum_fiberwise_of_maps_to hall,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  change _ = l.rate g x * ∑ w ∈ part g l B a v, g.P.invProb l.q w
  by_cases he : Decode.broke l.q l.θ v = 0
  · rw [part_split,masses,ite_eq_left he,mul_assoc]
  · have hz : part g l B a v = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨hi,hv⟩ := mem_filter.mp hw
      obtain ⟨hm,hit⟩ := mem_filter.mp hi
      exact he (hv ▸ guard_hit hl hp hm (old_win hit))
    rw [hz,sum_empty,mul_zero,masses,ite_eq_right he,zero_mul]

theorem arm_bound (hd : Allocation g x d) (hs : Measured A g x d)
    (hp : selected p) (hx : 0 < x) (old : Except goal B p.m P k M U L)
    (bad : Offends (reduced p) goal x P k M U L) (a : Bool) :
    2*(∑ i ∈ d.starts, (d.book i).rate g x *
      ∑ w ∈ hits (d.book i) g B a, g.P.invProb (d.book i).q w) ≤ limit p * unit p := by
  obtain ⟨h₂,hC,hE,hD,_⟩ := Amber.data hp
  have h : ∀ j ∈ slots g d, paid g d B a j ^ 33 * 2^(1+((count p)-2)+(p.B+2)) ≤ bill d j := by
    intro j hj
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    simp only [paid,bill,unpair_encode]
    rw [show 1+((count p)-2)+(p.B+2) = 1+(count p)+p.B by omega]
    exact amount_cost (hd.good i hi) hp hx old bad a hv
  have e := Margin.average (slots g d) (classes A g x d).mu (bill d) (paid g d B a)
    (limit p) (unit p) (p.B+2) ((count p)-2) (slot_nonneg hd A)
    (fun _ _ => amount_nonneg ..) hC hE hD (bound_bill hd A) h
  rw [max_eq_left (bound_mass hs hp), sum_slots] at e
  refine le_trans (le_of_eq ?_) e
  apply congrArg (fun z : ℚ => 2*z)
  refine sum_congr rfl fun i hi => ?_
  simp only [classes,paid,unpair_encode]
  exact (arm_sum (hd.good _ hi) hp B a).symm

theorem both (hd : Allocation g x d) (hs : Measured A g x d)
    (hp : selected p) (hx : 0 < x) (old : Except goal B p.m P k M U L)
    (bad : Offends (reduced p) goal x P k M U L) :
    (deck d g x B).sample.family.arms ≤ limit p * unit p := by
  have e₀ := arm_bound hd hs hp hx old bad false
  have e₁ := arm_bound hd hs hp hx old bad true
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

theorem secure (hp : selected p) (hc : Centering g.P A Y) (R : One g.P Y)
    (hd : Allocation g x d) (hs : Measured A g x d)
    (hx : 0 < x) (old : Except goal B p.m P k M U L)
    (bad : Offends (reduced p) goal x P k M U L) :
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
  have h₁ := charge_bound hp hc R hd hs B
  have h₂ := both hd hs hp hx old bad
  have h₄ := Sample.keep hz
  change E.sample.family.clock ≤ _ at h₁
  change E.sample.family.arms ≤ _ at h₂
  let a := limit p * extra p + p.H - (post p).H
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



#print axioms transfer
#print axioms amount_cost
#print axioms both
#print axioms secure

end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate
end
