module
public import D37SlopeDual
public import D37PoolTerms
public import D37SlopeShared

/-!
# Variance with the twenty refined bands

Use a separate multiplier for each of the 61 eligible counts in the
first twenty bands. Subsequent bands and all the remaining counts
use the existing certificates at their original prices.
-/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Slope
open Finset _root_.CollatzLocal _root_.CollatzLocal.Five CollatzPosDens
open Hulls Tail NoiseRaw
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32000
variable {r : ℕ}

def relaxed : Datum := { datum 20 with sigma := SlopeRaw.sigma }

private theorem refund (l : NoiseRaw.Row) (r : ℕ) :
    TwiceRaw.refund l r 61 = ∑ i ∈ Twice.slots r, PremiumRaw.charge l r i := by
  rw [Twice.slots,sum_image (Twice.idx_inj r)]
  suffices ∀ n, TwiceRaw.refund l r n =
      ∑ j ∈ range n, PremiumRaw.charge l r (TwiceRaw.idx r j) from this _
  intro n
  induction n with
  | zero => simp [TwiceRaw.refund]
  | succ n ih => rw [TwiceRaw.refund,ih,sum_range_succ]

private theorem spend (l : NoiseRaw.Row) (r : ℕ) :
    SlopeDualRaw.spend l r 61 = ∑ i ∈ Twice.slots r, SlopeDualRaw.charge l r i := by
  rw [Twice.slots,sum_image (Twice.idx_inj r)]
  suffices ∀ n, SlopeDualRaw.spend l r n =
      ∑ j ∈ range n, SlopeDualRaw.charge l r (TwiceRaw.idx r j) from this _
  intro n
  induction n with
  | zero => simp [SlopeDualRaw.spend]
  | succ n ih => rw [SlopeDualRaw.spend,ih,sum_range_succ]

private theorem settle {J R : Finset ℕ} {f p : ℕ → ℝ} {u v : ℕ → ℕ}
    {a b L : ℕ} (hs : J ⊆ R)
    (h₀ : ∀ i ∈ R, f i ≤ (u i:ℝ) / 10^9)
    (h₁ : ∀ i ∈ J, f i ≤ ((v i:ℝ)+p i) / 10^9)
    (h₂ : (∑ i ∈ J, p i) ≤ (L:ℝ)) (h₃ : (∑ i ∈ R, u i) ≤ a)
    (h₄ : (a + ∑ i ∈ J, v i) + L ≤ (b + ∑ i ∈ J, u i)) :
    (∑ i ∈ R, f i) ≤ (b:ℝ)/10^9 := by
  have hv : ((a:ℝ) + ∑ i ∈ J, (v i:ℝ)) + (L:ℝ) ≤
      ((b:ℝ) + ∑ i ∈ J, (u i:ℝ)) := by exact_mod_cast h₄
  have hu : (∑ i ∈ R, (u i:ℝ)) ≤ a := by exact_mod_cast h₃
  have hleft := sum_le_sum (s:=R \ J) (fun i hi => h₀ i (mem_sdiff.mp hi).1)
  have hright := sum_le_sum h₁
  rw [← sum_div] at hleft
  rw [← sum_div,sum_add_distrib] at hright
  rw [← sum_sdiff hs] at hu ⊢
  linarith only [h₂,hleft,hright,hu,hv]

attribute [local irreducible] Hulls.joint PoolRaw.U PoolRaw.V Twice.part
private theorem slot_bound (hq : Pool.Quotes) (hc : ArcCover) (hr : r < 20)
    {a : ℕ} (ha : mesh r < a) (hb : a ≤ mesh (r+1))
    {x : Z} (hx : IsUnit x) {i : ℕ} (hi : i ∈ Twice.slots r)
    {l : NoiseRaw.Row} (hcost : SlopeDualRaw.charge l r i < 10^11) :
    ‖Hulls.joint (616+stop (r+1)) a x i‖^2 / diagonal (r+1) (line l) i ≤
    ((SlopeDualRaw.charge l r i:ℝ)+(SlopeRaw.t r (PremiumRaw.start r+1-i):ℝ)*Twice.part x a r i^2)/10^9 := by
  have hslot := hq (r:=r) (a:=a) (x:=x) (i:=i) hc hr ha hb hx hi
  refine slope_price (by omega : r < 46) l i hcost (norm_nonneg _) ?_
  exact hslot

set_option maxHeartbeats 1200000 in
theorem tested (h : Ramp.Weighted 4) (hq : Pool.Quotes) (hc : ArcCover) (hr : r < 46) :
    Allowance.Test r (line (recordAt set20 r)) ((SlopeDualRaw.price r:ℝ)/10^9) := by
  by_cases he : 20 ≤ r
  · have hw : Ramp.Weighted (9/2) := fun z hu hz => (h z hu hz).trans (by norm_num)
    rw [SlopeDualRaw.price,ite_eq_right (not_lt.mpr he)]
    exact Twice.tested hw hc hr
  have hr20 := lt_of_not_ge he
  intro a ha hb ξ hξ
  let l := recordAt set20 r
  have ht : PremiumRaw.tally l r 1392 ≤ PremiumRaw.price r := (PremiumRaw.rates r hr).1
  rw [Premium.pieces] at ht
  have hp (i : ℕ) (hi : i ∈ range 1392) :
      0 < diagonal (r+1) (line l) i ∧
      ‖wave (616+stop (r+1)) ξ i‖^2 / diagonal (r+1) (line l) i ≤
        (PremiumRaw.charge l r i:ℝ)/10^9 := by
    have hu := (single_le_sum (fun j _ => Nat.zero_le (PremiumRaw.charge l r j)) hi).trans ht
    exact Premium.position hr l i (hu.trans_lt (PremiumRaw.rates r hr).2.2.1)
      (norm_nonneg _) (Premium.wave_short hc hr ha hb hξ i)
  obtain ⟨x,hx,eq⟩ := move_unit (by omega : 0 < a)
    (hb.trans (schedule.2.2 r (by unfold steps; omega)).2.2.1) hξ (616+stop (r+1))
  have hz : PremiumRaw.price r+SlopeDualRaw.spend l r 61+SlopeRaw.cap r ≤
      SlopeDualRaw.price r+TwiceRaw.refund l r 61 := (SlopeDualRaw.rates r hr20).2.2
  have hv : SlopeDualRaw.spend l r 61 < 10^11 := (SlopeDualRaw.rates r hr20).2.1
  rw [spend,refund] at hz
  rw [spend] at hv
  refine ⟨fun i hi h0 => ((hp i hi).1.ne' h0).elim,?_⟩
  have hshared := shared (r:=r) (a:=a) (x:=x) hr20 ha hb hx
  refine settle (Twice.covers hr) (fun i hi => (hp i hi).2) ?_ hshared ht hz
  intro i hi
  have hcost := (single_le_sum (fun j _ => Nat.zero_le (SlopeDualRaw.charge l r j)) hi).trans_lt hv
  have hs := slot_bound (r:=r) (a:=a) (x:=x) (i:=i) (l:=l) hq hc hr20 ha hb hx hi hcost
  rw [← congrFun eq i] at hs
  exact hs

theorem early_sum (n : ℕ) :
    (SlopeDualRaw.early n:ℝ) =
      ∑ i ∈ range n, (SlopeDualRaw.price i:ℝ)*(recordAt set20 i).cap := by
  induction n with
  | zero => simp [SlopeDualRaw.early]
  | succ n ih => rw [SlopeDualRaw.early,Nat.cast_add,ih,sum_range_succ,Nat.cast_mul]

theorem early_bound (hw : Ramp.Weighted 4) (hq : Pool.Quotes) : ∑ i ∈ range 46, debit (datum 20) i ≤ (SlopeDualRaw.early 46:ℝ)/10^33 := by
  rw [early_sum,sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  have hv : 0 < (SlopeDualRaw.price i:ℝ)/10^9 :=
    div_pos (Nat.cast_pos.mpr (SlopeDualRaw.positive i hi)) (by norm_num)
  exact (Allowance.priced_row (Fluctuation.covers (Or.inl rfl)) paid20 (by unfold steps;omega) hv
    (tested hw hq _root_.CollatzLocal.Narrow.Trace.arc_cover hi)).trans_eq (by ring)

theorem budget (hw : Ramp.Weighted 4) (hq : Pool.Quotes) : Budget relaxed := by
  let d := datum 20
  have hd := Fluctuation.covers (j:=20) (Or.inl rfl)
  have h : (SlopeDualRaw.early 46:ℝ) + ((AnchorRaw.reserve set20 26:ℝ) +
      (3446^2+885^2+400^2)*10^15)*10^6 ≤ (SlopeRaw.sigma:ℝ)^2 * 10^21 := by
    exact_mod_cast SlopeDualRaw.fit
  have e72 : debit d 72 ≤ ((3446:ℝ)/10^6)^2 := by
    have h' := Tail.late_bill hd (by decide : 72 < steps) le_rfl
    rw [show Tail.quota 72 = 3446 by decide,Nat.cast_ofNat] at h'
    exact h'
  have e73 : debit d 73 ≤ ((885:ℝ)/10^6)^2 := by
    have h' := Tail.late_bill hd (by decide : 73 < steps) (by decide)
    rw [show Tail.quota 73 = 885 by decide,Nat.cast_ofNat] at h'
    exact h'
  have e74 : debit d 74 ≤ ((400:ℝ)/10^6)^2 := by
    have h' := Tail.late_bill hd (by decide : 74 < steps) (by decide)
    rw [show Tail.quota 74 = 400 by decide,Nat.cast_ofNat] at h'
    exact h'
  change (∑ i ∈ range (46+26+1+1+1), debit d i) ≤ ((SlopeRaw.sigma:ℝ)/10^6)^2
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_add]
  have hm := Allowance.reserve_bound hd paid20 both_middle.1 Allowance.both_high.1
  have hl := early_bound hw hq
  change ∑ i ∈ range 46, debit d i ≤ _ at hl
  change ∑ i ∈ range 26, debit d (46+i) ≤ _ at hm
  linarith only [hl,hm,e72,e73,e74,h]

theorem noise (hw : Ramp.Weighted 4) (hq : Pool.Quotes) : Noise relaxed := by
  refine noise_of_bands (d:=relaxed) (rows_checked 20 (by decide)) ?_
  exact ⟨steps,mesh,stop,schedule.1.trans (by decide +kernel),schedule.2.1,
    fun i hi => (schedule.2.2 i hi).1.le,
    fun i hi => (schedule.2.2 i hi).2.2.2.1,budget hw hq⟩

#print axioms tested
#print axioms early_bound
#print axioms budget
#print axioms noise
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Slope
end
