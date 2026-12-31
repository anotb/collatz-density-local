module
public import D37DeltaBloomAmber

/-! The two terminal choices use at most one extra doubling. Keep the old growth and mark controls. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate
open Finset Encodable _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
open Decode (State Move Path History)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def billBits (p : Config) : ℕ := Amber.level p + p.B + 16 + Amber.count p
def reduced (p : Config) : Config := {p with fee := billBits p}

theorem fee_eq (p : Config) : billBits p + 16 = Amber.billBits p := by
  unfold billBits Amber.billBits
  omega

section Price
variable {goal : ℕ → Prop} {x P k M U L D : ℕ}
variable {k' M' U' L' : ℕ}

private theorem one_short {T : Finset BWord} {w : BWord} {j : BWord → ℕ}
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
theorem short_cap {S : Finset BWord} {B : Finset ℕ}
    (u : BWord) (j : BWord → ℕ)
    (hx : 0 < x) (hs : Free S)
    (ho : Except goal B M' P k M U L)
    (hj : ∀ w ∈ S, j w ≤ 1)
    (hp : ∀ w ∈ S, Fits (admissible B M') x k' M' U' L' (u ++ (w ++ doubles (j w))))
    (hf : ¬ Reach goal x (P+D) (k+k') (M+M') (U+U') (L+L')) :
    (2:ℚ)^D * 3^ones u * (∑ w ∈ S, bwt w) ≤ 2^(u.length+1) := by
  classical
  have chooseT : ∀ w, ∃ T : Finset BWord, w ∈ S →
      1 ≤ (2:ℚ)^P * ∑ v ∈ T, bwt v ∧
        ∀ v ∈ T, Fits goal x (k+k') (M+M') (U+U') (L+L') (long u j ⟨w,v⟩) := by
    intro w
    by_cases hw : w ∈ S
    · have hh := hp w hw
      obtain ⟨hb,hu,hpos⟩ := hh.2.1
      obtain ⟨T,hT,hW⟩ := ho _ hb hu hpos
      refine ⟨T,fun _ => ⟨hT,?_⟩⟩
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
    refine ⟨W,ha,?_⟩
    intro t ht
    obtain ⟨⟨w,v⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hw,hv⟩ := mem_sigma.mp h
    exact (hh w hw).2 v hv
  have hw : (3:ℚ)^ones u * (∑ w ∈ S, bwt w) ≤
      2^(u.length+1) * 2^P * ∑ v ∈ W, bwt v := by
    unfold W
    rw [sum_image (free_inj u j hs),sum_sigma,mul_sum,mul_sum]
    exact sum_le_sum (fun w h => one_short (hj w h) (hh w h).1 u)
  calc
    _ = (2:ℚ)^D * (3^ones u * (∑ w ∈ S, bwt w)) := mul_assoc _ _ _
    _ ≤ 2^D * (2^(u.length+1) * 2^P * ∑ v ∈ W, bwt v) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 2^(u.length+1) * (2^(P+D)*(∑ v ∈ W, bwt v)) := by rw [pow_add 2 P]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hc.le


/-- Reuse the fractional-power comparison at its original normalization.
The same factor of 2^16 multiplies both sides of the new visible estimate. -/
theorem rescale {D i t k₀ : ℕ} {S : Finset BWord}
    (h : (2:ℚ)^D * 3^k₀ * (∑ w ∈ S, bwt w) ≤ 2^(i+t+1)) :
    (2:ℚ)^(D+16) * 3^k₀ * (∑ w ∈ S, bwt w) ≤ 2^(i+t+17) := by
  rw [pow_add _ D, show i+t+17 = i+t+1+16 by omega, pow_add _ (i+t+1)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℚ) ≤ 2^16))
  ring

end Price

variable {p : Config} {g : Tables p} {x : ℕ} {l : Launch}
  {a : Bool} {v w u : Path} {B : Finset ℕ} {d : Batch} {A : Potential}
  {goal : ℕ → Prop} {P k M U L : ℕ}


def win (l : Launch) (p : Config) (B : Finset ℕ) (w : Path) (a : Bool) : Prop :=
  l.clear p w ∧ l.fits p w ∧
    ∃ j : ℕ, j < 2 ∧ (2^j * Margin.coord a (l.endAt p w))%3^p.m ∉ B

def hits (l : Launch) (g : Tables p) (B : Finset ℕ) (a : Bool) : Finset Path :=
  (g.P.all l.q p.J).filter fun w => win l p B w a

theorem old_win (h : win l p B w a) : l.win p B w a := by
  obtain ⟨u,v,j,hj,h'⟩ := h
  exact ⟨u,v,j,by omega,h'⟩

theorem short_cross {a : Bool} (hl : Valid g x l) (hp : selected p)
    (hw : w ∈ g.P.all l.q p.J) (hit : win l p B w a) :
    ∃ v j, v <+: w ∧ j ≤ 1 ∧ Margin.Cross p B a l.q v j := by
  obtain ⟨hJ,hv,_⟩ := (g.P.mem_all hl.ok _ _).mp hw
  obtain ⟨ha,hb,j,hj,hopen⟩ := hit
  let v := l.cut p w
  have he : v <+: w := l.q.cut_prefix _ _
  have hc : l.q.valid v := Decode.State.cut_valid hv _
  have ht : l.q.early (24576*3^p.m) v := l.q.cut_early _ _
  have away : l.q.away p.L v :=
    Decode.State.away_of_survival hc hl.low (Decode.saved_survives ha.1) ha.2
  obtain ⟨hL,hU⟩ := size hp
  have horizon : 16*3^p.n ≤ (2:ℕ)^w.length := by
    rw [hJ]
    exact Guard.horizon_power hp
  have reached : 24576*3^p.m ≤ (l.q.finish v).d.natAbs :=
    Decode.State.must_cross hv hL hl.low hl.high ha.2 horizon hb
  have len : 0 < v.length := by
    apply List.length_pos_iff.mpr
    intro h
    rw [h,Decode.State.finish_nil] at reached
    have lo : 24576 ≤ 24576*3^p.m := Nat.le_mul_of_pos_right _ (by positivity)
    have hi := hl.small
    omega
  obtain ⟨lo,hi⟩ := Decode.State.scale_bounds hc (checks hp).precision.1 hL hU
    ht away hl.small reached hl.low hl.high ha.2
  change p.m + (l.q.finish v).h ≤ p.n at hb
  refine ⟨v,j,he,by omega,len,by omega,lo,hi,by omega,?_⟩
  have hq := Decode.State.finish_ok hc
  cases a
  · exact unit_rotate hq.1 hq.2.2.1 hopen
  · exact unit_rotate hq.2.1 hq.2.2.2.1 hopen


/-- Only the two visible flags change. Credit and clock still inspect
the very same history, independently of the terminal set. -/
def trace (l : Launch) (p : Config) (B : Finset ℕ) (w : Path) : Trace :=
  {l.trace p B w with first := decide (win l p B w false)
                      second := decide (win l p B w true)}

def deck (d : Batch) (g : Tables p) (x : ℕ) (B : Finset ℕ) : Deck :=
  {d.deck g x B with trace := fun i => trace (d.book i) p B}

theorem trace_physical (hl : Valid g x l) (hw : l.q.valid w) (B : Finset ℕ) :
    (trace l p B w).Physical := by
  have h := hl.physical hw B
  exact ⟨h.budget,h.bounded,h.scale,h.variation,h.upper,h.reaches⟩

#print axioms fee_eq
#print axioms short_cap
#print axioms short_cross
#print axioms trace_physical

end
end CollatzLocal.Narrow.DensityRoute.Port.Stage.Physical.Clock.Shift.Gate
end
