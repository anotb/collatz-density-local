module
public import D37DeltaBloomSharp
public import D37SummitOpen

/-! Use the one-sided cost and conditional prediction bound directly at each
pass. All launch, duration, predictor and physical checks are unchanged. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Amber
open Finset _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Decode (State Move Path)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000
def post (p : Config) : Config :=
  {p with H := p.H + limit p * (unit p + extra p) - (p.C:ℚ)/1000000 * p.E
          q := ((if p.n=2808 then 1351596362 else if p.n=3762 then 1571132628 else if p.n=5030 then 2084266346 else if p.n=6719 then 2779691128 else 3659094412 : ℕ) : ℚ) / 10^9}
theorem checked {p : Config} (hp : selected p) : Checks (post p) := by
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> constructor <;> decide +kernel
variable {p : Config} {g : Tables p} {x : ℕ} {B : Finset ℕ} {d : Batch}
  {A : Potential} {Y : Increment} {goal : ℕ → Prop} {P k M U L : ℕ}

theorem secure (hp : selected p) (hc : Centering g.P A Y) (R : One g.P Y)
    (hd : Allocation g x d) (hs : Measured A g x d)
    (hx : 0 < x) (old : Except goal B p.m P k M U L)
    (bad : Offends (reduced p) goal x P k M U L) :
    ∃ t : Family, Retained (post p) t (d.deck g x B).sample.value := by
  let E := d.deck g x B
  have hw : ∀ i ∈ E.starts, 0 ≤ E.w i := fun _ h => (hd.good _ h).weight
  have hz : E.sample.Physical := by
    apply Deck.sample_physical E hw
    · exact fun _ _ _ _ => g.P.inv_nonneg _ _
    · intro i hi w hw'
      have h := hd.good i hi
      exact h.physical ((g.P.mem_all h.ok _ _).mp hw').2.1 _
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


def Comparer (goal : ℕ → Prop) : Prop :=
  ∀ p : Config, selected p → ∀ (B : Finset ℕ) (P k M U L : ℕ),
    Except goal B p.m P k M U L → Account (post p) B (Trial (reduced p) goal P k M U L)
theorem comparison (h : Conditions) (goal : ℕ → Prop) : Comparer goal := by
  intro p hp B P k M U L old
  obtain ⟨g,A,Y,turn,ht,hc,⟨R⟩,basis⟩ := h p hp
  have ep := Decode.endpoint turn (checks hp).precision.1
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
  have roots : ∀ r : ℕ, ∃ y : ℕ, r ∈ F →
      y % 3^p.n = r ∧ ¬3 ∣ y ∧ 0 < y ∧ Offends (reduced p) goal y P k M U L := by
    intro r
    by_cases hr : r ∈ F
    · obtain ⟨y,hy,h₁,h₂,ho⟩ := (mem_filter.mp hr).2
      exact ⟨y,fun _ => ⟨hy,h₁,h₂,ho⟩⟩
    · exact ⟨1,fun hf => (hr hf).elim⟩
  let f := fun r => (roots r).choose
  have sel (r : ℕ) (hr : r ∈ F) : f r % 3^p.n = r ∧ ¬3 ∣ f r ∧
      0 < f r ∧ Offends (reduced p) goal (f r) P k M U L := (roots r).choose_spec hr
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
  refine account_of_enlarged (checked hp)
    (fun r => (population g B f b r).sample.value) ?_ (hi.upper hp (unrestricted (g:=g) ep B))
  intro r hr
  obtain ⟨_,_,hx,ho⟩ := sel r hr
  exact secure hp hc R (hi.priced r hr) ((data r).choose_spec hr).2 hx old ho

theorem advance {goal : ℕ → Prop} {p : Config} {P k M U L : ℕ} {f : ℚ}
    (h : Track goal p.m P k M U L f) (s : Comparer goal) (hp : selected p) :
    Track goal p.n (P+(billBits p)) (k+(p.n-p.m)) (M+p.m) (U+p.rise) (L+11) (Stage.next (post p) f) := by
  obtain ⟨B,hf,ho⟩ := h
  have c := checked hp
  refine ⟨Trial (reduced p) goal P k M U L, ((s p hp B P k M U L ho).step c).trans ?_,
    except_failures goal p.n (P+(billBits p)) (k+(p.n-p.m)) (M+p.m) (U+p.rise) (L+11)⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fraction_nonneg _ _) hf 2) c.multiplier.1


end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Amber
namespace CollatzLocal.Narrow.DensityRoute.Port.AmberCredit
open Stage Stage.Physical.Clock.Shift.Amber
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
open Opening (failures_card)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000
def beginPrice : ℚ := 71540418/(100000000*2^24)
def endPrice : ℚ := 851/(1000*2^762)
theorem opening_coefficient : (100000000:ℕ)^65536 ≤ 71540418^65536*2^31665 := by decide +kernel

theorem aggregate :
    Stage.next (post p5) (Stage.next (post p4) (Stage.next (post p3) (Stage.next (post p2) (Stage.next (post p1) beginPrice)))) ≤ endPrice := by
  decide +kernel

private theorem scale {t n p a b j l : ℕ} (hp : p ≠ 0) (hr : a^p ≤ b^p * 2^j)
    (h : t^p * 2^(j+l*p) ≤ n^p) : t*(a*2^l) ≤ n*b := by
  apply (Nat.pow_le_pow_iff_left hp).mp
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)).trans ?_
  rw [mul_assoc (b^p), ← pow_add, mul_comm (b^p), ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem scaled_card {t n : ℕ} (h : t^65536 * 2^1604529 ≤ n^65536) :
    t*(100000000*2^24) ≤ n*71540418 :=
  scale (l:=24) (by decide : (65536:ℕ) ≠ 0) opening_coefficient h

theorem rational_card {i j m : ℕ} {E : Finset ℕ}
    (hm : 0 < m) (hE : E.card ≤ i + j)
    (hi : i^65536 * 2^1604529 ≤ (3^(m-1))^65536)
    (hj : j^65536 * 2^1604529 ≤ (3^(m-1))^65536) :
    Stage.fraction m E ≤ beginPrice := by
  have v1 := scaled_card hi
  have v2 := scaled_card hj
  clear hi hj
  have v : (3 * E.card) * (100000000*2^24) ≤ 71540418 * (2 * 3^m) := by
    rw [show 3^m = (3:ℕ) * 3^(m-1) by rw [← pow_succ', show m-1+1 = m by omega]]
    calc
      _ = 3 * (E.card * (100000000 * 2^24)) := mul_assoc _ _ _
      _ ≤ 3 * ((i+j) * (100000000 * 2^24)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hE)
      _ ≤ 3 * (3^(m-1)*71540418 + 3^(m-1)*71540418) := by rw [add_mul]; exact Nat.mul_le_mul_left _ (Nat.add_le_add v1 v2)
      _ = _ := by ring
  unfold Stage.fraction beginPrice
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast v


open Summit
open Opening (route_outside)
open Long (native)
variable {T b p x d : ℕ} {good : ℕ → Prop}

theorem opening
    (h : Cell (native T good) 1560 37 b d)
    (hd : 1604529 ≤ d)
    (hc : 60*37 + 8*b + T = 17757+p) :
    ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      Stage.fraction 2091 E ≤ beginPrice ∧ Long.Suffixes p E good := by
  let f := Opening.failures (native T good) 1610 481 (60*37+8*b)
  have h' : Cell (native T good) 1560 37 b 1604529 := Deficit.mono h (by decide) le_rfl hd
  have hsub (i : ℕ) (hi : i < 3) : f i ⊆ range (3^2091) :=
    Opening.failures_sub _ 1610 481 _ (by decide) hi
  refine ⟨f 1 ∪ f 2,union_subset (hsub 1 (by decide)) (hsub 2 (by decide)),?_,?_⟩
  · refine rational_card (by decide)
      ((card_union_le _ _).trans (Nat.add_le_add (failures_card _ 1610 481 _ 1)
        (failures_card _ 1610 481 _ 2))) ?_ ?_
    · exact h' 1 (.inl rfl)
    · exact h' 2 (.inr rfl)
  · rintro y ⟨he,hu,hy⟩
    exact blocks (route_outside _ 1610 481 _ (by decide) hu he) hy hc


theorem five {E : Finset ℕ} (hi : fraction 2091 E ≤ beginPrice)
    (h : Stage.Physical.Clock.Shift.Conditions) :
    ∃ B : Finset ℕ, fraction 8972 B ≤ endPrice ∧
      Stage.Except (Target E) B 8972 19755 6881 20410 287 55 := by
  have s := comparison h (Target E)
  have h0 : Track (Target E) 2091 0 0 0 0 0 beginPrice := ⟨E,hi,start E⟩
  have h1 := Stage.Physical.Clock.Shift.Amber.advance (p:=p1) h0 s (.inl rfl)
  have h2 := Stage.Physical.Clock.Shift.Amber.advance (p:=p2) h1 s (.inr (.inl rfl))
  have h3 := Stage.Physical.Clock.Shift.Amber.advance (p:=p3) h2 s (.inr (.inr (.inl rfl)))
  have h4 := Stage.Physical.Clock.Shift.Amber.advance (p:=p4) h3 s (.inr (.inr (.inr (.inl rfl))))
  have h5 := Stage.Physical.Clock.Shift.Amber.advance (p:=p5) h4 s (.inr (.inr (.inr (.inr rfl))))
  obtain ⟨B,hB,hg⟩ := h5
  exact ⟨B,hB.trans aggregate,hg⟩



#print axioms Stage.Physical.Clock.Shift.Amber.comparison
#print axioms opening
#print axioms five
end CollatzLocal.Narrow.DensityRoute.Port.AmberCredit
end
