module
public import D37DeltaGateArms
public import D37DeltaBloomWindow

/-! Charge each retained label only when its two tested rotations both fail on each arm. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate
open Finset Encodable _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Decode (State Move Path History)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

open Amber (post)
variable {p : Config} {g : Tables p} {x : ℕ} {l : Launch}
  {a : Bool} {v w u : Path} {B : Finset ℕ} {d : Batch} {A : Potential}
  {goal : ℕ → Prop} {P k M U L : ℕ}


private theorem pair_blocked {m y : ℕ}
    (h : ∀ i : ℕ, i < 2 → (2^i*y)%3^m ∈ B) :
    Decode.Two m B (y%3^m) := by
  constructor
  · simpa only [pow_zero,one_mul] using h 0 (by decide)
  · have hd : (2*(y%3^m))%3^m = (2*y)%3^m := by
      rw [Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod]
    rw [hd]
    simpa only [pow_one] using h 1 (by decide)

theorem retained_data (h : 0 < (trace l p B w).take) :
    l.clear p w ∧ l.fits p w ∧ (Decode.Two p.m B ((l.endAt p w).x%3^p.m) ∧ Decode.Two p.m B ((l.endAt p w).y%3^p.m)) ∧
      (trace l p B w).take = Decode.clip l.q (l.cut p w) := by
  unfold Trace.take at h ⊢
  split at h
  · rename_i hh
    obtain ⟨hs,hx,hm,hf,ht⟩ := hh
    have hc : l.clear p w := ⟨of_decide_eq_true hs,hx⟩
    have hm' : ¬ (l.clear p w ∧ ¬ l.fits p w) := of_decide_eq_false hm
    have hk : l.fits p w := Classical.byContradiction fun he => hm' ⟨hc,he⟩
    have hf' : ¬ win l p B w false := of_decide_eq_false hf
    have ht' : ¬ win l p B w true := of_decide_eq_false ht
    refine ⟨hc,hk,⟨?_,?_⟩,?_⟩
    · apply pair_blocked
      intro i hi
      by_contra he
      exact hf' ⟨hc,hk,i,hi,he⟩
    · apply pair_blocked
      intro i hi
      by_contra he
      exact ht' ⟨hc,hk,i,hi,he⟩
    · have he : (trace l p B w).safe = true ∧
          (trace l p B w).X < (trace l p B w).b ∧
          (trace l p B w).rank = false ∧ (trace l p B w).first = false ∧
          (trace l p B w).second = false := ⟨hs,hx,hm,hf,ht⟩
      rw [ite_eq_left he]
      rfl
  · exact (lt_irrefl _ h).elim

theorem retained (hl : Valid g x l) (hw : w ∈ g.P.all l.q p.J)
    (h : 0 < (trace l p B w).take) :
    (l.log x w).Retained g.T p.m p.n p.L p.R p.J (range (3^p.m)) ∧
    Decode.Both p.m B (((l.log x w).stop p.m).label p.m) := by
  obtain ⟨hj,hv,_⟩ := (g.P.mem_all hl.ok _ _).mp hw
  obtain ⟨ha,hb,hc,_⟩ := retained_data h
  have all : (l.endAt p w).blocked p.m (range (3^p.m)) :=
    ⟨fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity)),
     fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  exact ⟨⟨hl.rot,hl.first,hl.second,hl.X,hl.Y,hv,hj,hb,hl.small,hl.nonzero,
    ⟨l.θ,hl.low,hl.high,Decode.saved_survives ha.1,ha.2⟩,all⟩,hc⟩



def ledger (g : Tables p) (B : Finset ℕ) (x : ℕ → ℕ) (d : ℕ → Batch) (r : ℕ) :
    Deck := deck (d r) g (x r) B

section Collection
variable {F : Finset ℕ} {root : ℕ → ℕ} {b : ℕ → Batch}

theorem ledger_injective (h : Pool g F root b) (B : Finset ℕ) :
    Set.InjOn (tag root b) (↑(Deck.tickets (ledger g B root b) F) : Set Deck.Entry) := by
  rintro ⟨r,⟨i,w⟩⟩ hu ⟨s,⟨j,v⟩⟩ hv he
  have hr : r ∈ F := (Deck.mem_tickets.mp hu).1
  have hs : s ∈ F := (Deck.mem_tickets.mp hv).1
  have hroot : root r = root s := congrArg History.root he
  have hrs : r=s := by rw [← h.residue r hr, ← h.residue s hs, hroot]
  subst s
  obtain ⟨⟨hi,_⟩,_⟩ := Deck.kept_mem.mp (Deck.mem_tickets.mp hu).2
  obtain ⟨⟨hj,_⟩,_⟩ := Deck.kept_mem.mp (Deck.mem_tickets.mp hv).2
  have hij : i=j := (h.priced r hr).unique i hi j hj
    (congrArg History.rot he) (congrArg History.q he)
  have hw : w=v := congrArg History.w he
  subst j
  subst v
  rfl

theorem ledger_sum (h : Pool g F root b) (B : Finset ℕ) :
    (∑ r ∈ F, (ledger g B root b r).sample.value) ≤
      ∑ v ∈ (Deck.tickets (ledger g B root b) F).image (tag root b),
        v.fullPay p.m g.P g.α := by
  refine Deck.collect (ledger g B root b) (tag root b) (History.fullPay p.m g.P g.α)
    (fun r hr i hi => ((h.priced r hr).good i hi).weight)
    (fun _ _ _ _ _ _ => g.P.inv_nonneg _ _) (ledger_injective h B) ?_
  rintro ⟨r,⟨i,w⟩⟩ he
  let l := (b r).book i
  have hv : 0 < (trace l p B w).take := (Deck.kept_mem.mp (Deck.mem_tickets.mp he).2).2
  have htake := (retained_data hv).2.2.2
  change l.rate g (root r) * (g.P.invProb l.q w * (trace l p B w).take) ≤
    l.rate g (root r) * g.P.invProb l.q w * Decode.clip l.q (l.cut p w)
  rw [htake,mul_assoc]

theorem ledger_upper (h : Pool g F root b) (hp : selected p)
    (ep : Decode.PairBound g.P p.m B) :
    p.adjust * (3 * (∑ r ∈ F, (ledger g B root b r).sample.value) / (2*3^p.n)) ≤
      525333/1000000 * (enlarged p.m B)^2 := by
  let S := (Deck.tickets (ledger g B root b) F).image (tag root b)
  have valid : ∀ v ∈ S, v.Retained g.T p.m p.n p.L p.R p.J (range (3^p.m)) ∧
      Decode.Both p.m B ((v.stop p.m).label p.m) := by
    intro v hv
    obtain ⟨⟨r,⟨i,w⟩⟩,he,rfl⟩ := mem_image.mp hv
    obtain ⟨hr,hk⟩ := Deck.mem_tickets.mp he
    obtain ⟨⟨hi,hw⟩,hz⟩ := Deck.kept_mem.mp hk
    exact retained ((h.priced r hr).good i hi) hw hz
  have distinct : Decode.Roots p.n S := by
    intro v hv u hu he
    obtain ⟨e,he',rfl⟩ := mem_image.mp hv
    obtain ⟨f,hf',rfl⟩ := mem_image.mp hu
    change root e.1 % 3^p.n = root f.1 % 3^p.n at he
    rw [h.residue _ (Deck.mem_tickets.mp he').1,h.residue _ (Deck.mem_tickets.mp hf').1] at he
    exact congrArg root he
  have hc := checks hp
  obtain ⟨hl,hu⟩ := size hp
  have hmn : p.m ≤ p.n := by have ht := hc.precision.2.1; omega
  exact Decode.Prices.full_short g.checked ep g.rotation hc.precision.1 hmn hl hu hc.rangeJ.2.1
    (Guard.horizon_power hp) S valid distinct F (fun r => (ledger g B root b r).sample.value)
    (ledger_sum h B)

end Collection

def Conditions : Prop :=
  ∀ p : Config, selected p → ∃ (g : Tables p) (A : Potential) (Y : Increment),
    (∀ B : Finset ℕ, Decode.PairBound g.P p.m B) ∧ Lift.Local g A ∧ Centering g.P A Y ∧ Nonempty (One g.P Y) ∧
    ∀ x : ℕ, x < 3^11 → ¬ 3 ∣ x → ∃ b : Batch, Lift.Basis g A x b

def Comparer (goal : ℕ → Prop) : Prop :=
  ∀ p : Config, selected p → ∀ (B : Finset ℕ) (P k M U L : ℕ),
    Except goal B p.m P k M U L → Account (post p) B (Trial (reduced p) goal P k M U L)

set_option maxHeartbeats 800000

private theorem invoice {F : Finset ℕ} (hp : selected p) (v : ℕ → ℚ)
    (hv : ∀ r ∈ F, ∃ z : Family, Retained (post p) z (v r))
    (hu : p.adjust * (3 * (∑ r ∈ F, v r) / (2*3^p.n)) ≤
      525333/1000000 * (enlarged p.m B)^2) : Account (post p) B F := by
  refine account_of_enlarged (B':=F) (B:=B) (Amber.checked hp) v hv ?_
  rw [show (post p).adjust = p.adjust from rfl,
      show (post p).n = p.n from rfl,show (post p).m = p.m from rfl]
  exact hu

/-- Keep the ledger estimate independent of how one representative
and its batch were chosen in each residue class. -/
private theorem assembled {F : Finset ℕ} {f : ℕ → ℕ} {b : ℕ → Batch} {Y : Increment}
    (hp : selected p) (hc : Centering g.P A Y) (R : One g.P Y)
    (ep : Decode.PairBound g.P p.m B) (old : Except goal B p.m P k M U L)
    (hi : Pool g F f b) (hm : ∀ r ∈ F, Measured A g (f r) (b r))
    (hs : ∀ r ∈ F, 0 < f r ∧ Offends (reduced p) goal (f r) P k M U L) :
    Account (post p) B F := by
  have upper := ledger_upper (B:=B) hi hp ep
  refine invoice (F:=F) (B:=B) hp (fun r => (ledger g B f b r).sample.value) ?_ upper
  intro r hr
  unfold ledger
  exact secure (x:=f r) (d:=b r) hp hc R (hi.priced r hr) (hm r hr) (hs r hr).1 old (hs r hr).2

private theorem choose_roots (p : Config) (goal : ℕ → Prop) (P k M U L : ℕ) :
    ∃ f : ℕ → ℕ, ∀ r ∈ Trial (reduced p) goal P k M U L,
      f r % 3^p.n = r ∧ ¬3 ∣ f r ∧ 0 < f r ∧ Offends (reduced p) goal (f r) P k M U L := by
  let F := Trial (reduced p) goal P k M U L
  have roots : ∀ r : ℕ, ∃ y : ℕ, r ∈ F →
      y % 3^p.n = r ∧ ¬3 ∣ y ∧ 0 < y ∧ Offends (reduced p) goal y P k M U L := by
    intro r
    by_cases hr : r ∈ F
    · obtain ⟨y,hy,h₁,h₂,ho⟩ := (mem_filter.mp hr).2
      exact ⟨y,fun _ => ⟨hy,h₁,h₂,ho⟩⟩
    · exact ⟨1,fun hf => (hr hf).elim⟩
  exact ⟨fun r => (roots r).choose,fun r hr => (roots r).choose_spec hr⟩

theorem comparison (h : Conditions) (goal : ℕ → Prop) : Comparer goal := by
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
  let F := Trial (reduced p) goal P k M U L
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

theorem advance {goal : ℕ → Prop} {p : Config} {P k M U L : ℕ} {f : ℚ}
    (h : Track goal p.m P k M U L f) (s : Comparer goal) (hp : selected p) :
    Track goal p.n (P+(billBits p)) (k+(p.n-p.m)) (M+p.m) (U+p.rise) (L+11) (Stage.next (post p) f) := by
  obtain ⟨B,hf,ho⟩ := h
  have c := Amber.checked hp
  refine ⟨Trial (reduced p) goal P k M U L, ((s p hp B P k M U L ho).step c).trans ?_,
    except_failures goal p.n (P+(billBits p)) (k+(p.n-p.m)) (M+p.m) (U+p.rise) (L+11)⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fraction_nonneg _ _) hf 2) c.multiplier.1


#print axioms retained
#print axioms ledger_upper
#print axioms comparison
#print axioms advance

end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate
end
