module
public import D37StageShiftProof
public import D37SummitOpen

/-! Moving two disclosed positions into the deterministic prefix divides
the remaining weight by exactly four in the growth comparison. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Amber
open Finset Encodable _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Decode (State Move Path)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000
def count (p : Config) : ℕ := if p.n=2808 then 164 else if p.n=3762 then 138 else if p.n=5030 then 119 else if p.n=6719 then 98 else 78
def unit (p : Config) : ℚ := ((if p.n=2808 then 665650681 else if p.n=3762 then 1149268567 else if p.n=5030 then 1712938731 else if p.n=6719 then 2662602724 else 4052740473 : ℕ):ℚ) / 10^10
def level (p : Config) := (583 * (158497*p.m + 300000) + 99999999)/100000000
def billBits (p : Config) := level p + p.B + 32 + count p
def reduced (p : Config) : Config := {p with fee := billBits p}

theorem data {p : Config} (hp : selected p) :
    2 ≤ count p ∧ 1/2 ≤ limit p ∧ 0 ≤ unit p ∧ 2^33 ≤ unit p^33*2^(count p-2) ∧
    583 * (158497*p.m + 300000) ≤ level p*100000000 := by
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem growth_power {p : Config} (c : selected p) :
    ((3:ℚ)^p.m * 2^3)^583 ≤ 2^(1000*(level p)) := by
  have hm : (3:ℚ)^100000 ≤ 2^158497 := by
    exact_mod_cast (by decide +kernel : (3:ℕ)^100000 ≤ 2^158497)
  have h : ((3:ℚ)^p.m*2^3)^100000 ≤ 2^(158497*p.m+300000) := by
    have e : ((3:ℚ)^p.m)^100000 ≤ 2^(158497*p.m) := by
      rw [← pow_mul, mul_comm p.m, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hm _
    rw [mul_pow,pow_add,← pow_mul (2:ℚ)]
    exact mul_le_mul_of_nonneg_right e (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (100000:ℕ) ≠ 0)).mp
  rw [← pow_mul,mul_comm (583:ℕ),pow_mul,← pow_mul (2:ℚ)]
  apply le_trans (pow_le_pow_left₀ (by positivity) h 583)
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  rw [Nat.mul_comm _ 583, Nat.mul_comm 1000 (level p), Nat.mul_assoc (level p)]
  exact (data c).2.2.2.2

theorem eligible_scale {p : Config} (c : selected p) (w : BWord) {k₀ p₀ : ℕ}
    (hk : p₀ ≤ k₀)
    (h : (3:ℚ)^p₀ ≤ 3^p.m * 2^3 * 3^k₀ * bwt w) :
    (3:ℚ)^(1000*p₀) ≤ 2^(1000*(level p))*3^(1000*k₀)*(bwt w)^583 := by
  have e (k : ℕ) : (3:ℚ)^(1000*k) = (3^k:ℚ)^583 * (3^k:ℚ)^417 := by
    rw [← pow_add,mul_comm (1000:ℕ),pow_mul]
  have h2 : (3:ℚ)^p₀ ≤ 3^k₀ := pow_le_pow_right₀ (by norm_num) hk
  rw [e p₀,e k₀]
  calc
    _ ≤ ((3:ℚ)^p.m * 2^3 * 3^k₀ * bwt w)^583 * (3^k₀:ℚ)^417 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h _)
          (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
          (pow_nonneg ((by positivity : (0:ℚ) ≤ 3^p₀).trans h) _)
    _ = ((3:ℚ)^p.m * 2^3)^583 * ((3^k₀)^583 * (3^k₀)^417) * (bwt w)^583 := by
          rw [mul_pow,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (growth_power c) (by positivity))
      (pow_nonneg (bwt_pos w).le _)


variable {p : Config} {g : Tables p} {x : ℕ} {l : Launch}
  {a : Bool} {v w u : Path} {B : Finset ℕ} {d : Batch} {A : Potential}
  {goal : ℕ → Prop} {P k M U L : ℕ}

def FitsShort (p : Config) (B : Finset ℕ) (x : ℕ) (u : BWord) (p₀ : ℕ)
    (w : BWord) (j : ℕ) : Prop :=
  0 < w.length ∧ j ≤ 17 ∧
  Fits (admissible B p.m) x (p.n-p.m) p.m p.rise 11 (u ++ (w ++ doubles j)) ∧
  (3:ℚ)^p₀ ≤ 3^p.m * 2^3 * 3^ones u * bwt w

theorem transfer {j p₀ : ℕ} {c : BWord}
    (he : Margin.Qualifies p B x c p₀ (Margin.visible a (v++u)) j)
    (h₂ : v.length = 2) (hu : 0 < u.length) :
    FitsShort p B x (c++Margin.visible a v) p₀ (Margin.visible a u) j := by
  rw [Margin.visible_append] at he
  obtain ⟨_,hj,hf,hb⟩ := he
  refine ⟨by rwa [Margin.Run.visible_length],hj,?_,?_⟩
  · simpa only [List.append_assoc] using hf
  apply hb.trans
  rw [ones_append,pow_add,bwt_append]
  rw [show bwt (Margin.visible a v) = (3:ℚ)^ones (Margin.visible a v) / 2^2 by
    rw [bwt,Margin.Run.visible_length,h₂]]
  exact le_of_eq (by ring)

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
  obtain ⟨u,j,hu,hc⟩ := hl.cross hp hm ht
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
  refine ⟨_,j,Margin.visible_prefix _ hpre, transfer ?_ h₂ (by rw [List.length_drop];omega)⟩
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
  have he₁ := visible_cap (D:=(billBits p)) c j hx free old (fun w hw => (pass w hw).2.1)
    (fun w hw => (pass w hw).2.2.1) bad
  have h₀ : l.q.p ≤ ones c := by
    rw [show c = l.u a ++ Margin.visible a v from rfl,ones_append,hl.marks]
    exact (Margin.rank_low a l.q).trans (Nat.le_add_right _ _)
  have he₂ := Margin.single sc T _ c.length 0 (billBits p) (ones c) l.q.p (level p) p.B (count p) hn ha
    (fun w hw => Amber.eligible_scale hp w h₀ (pass w hw).2.2.2) he₁ (Nat.le_refl _)
  have eq : c.length = (l.u false).length + 2 := by
    unfold c
    rw [List.length_append,Margin.Run.visible_length,hq.1]
    cases a
    · rfl
    · rw [hl.same]
  refine he₂.trans_eq ?_
  rw [Nat.add_zero,eq,pow_add,Launch.cost]
  ring

theorem arm_bound (hd : Allocation g x d) (hs : Measured A g x d)
    (hp : selected p) (hx : 0 < x) (old : Except goal B p.m P k M U L)
    (bad : Offends (reduced p) goal x P k M U L) (a : Bool) :
    2*(∑ i ∈ d.starts, (d.book i).rate g x *
      ∑ w ∈ (d.book i).hits g B a, g.P.invProb (d.book i).q w) ≤ limit p * unit p := by
  obtain ⟨h₂,hC,hE,hD,_⟩ := data hp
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
    (d.deck g x B).sample.family.arms ≤ limit p * unit p := by
  have e₀ := arm_bound hd hs hp hx old bad false
  have e₁ := arm_bound hd hs hp hx old bad true
  let f (a : Bool) := ∑ i ∈ d.starts, (d.book i).rate g x *
    ∑ w ∈ (d.book i).hits g B a, g.P.invProb (d.book i).q w
  have e : f false + f true ≤ limit p * unit p := by
    change 2*f false ≤ _ at e₀
    change 2*f true ≤ _ at e₁
    linarith only [e₀,e₁]
  let E := d.deck g x B
  change (∑ i ∈ E.starts, E.w i * (E.sample.avg (fun z => flag z.first) i +
    E.sample.avg (fun z => flag z.second) i)) ≤ _
  simpa only [Deck.sum_avg,mul_add,sum_add_distrib,f,Deck.avg,E,Batch.deck,Launch.trace,
    Launch.hits,sum_filter,flag,decide_eq_true_eq,mul_ite,mul_one,mul_zero] using e


#print axioms transfer
#print axioms amount_cost
#print axioms both
end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Amber
end
