module
public import D37TwicePrice

/-!
# Applying one weighted Fourier budget per band

The conditional part is precisely Ramp.Weighted (9/2). The 61 replaced
terms use a common multiplier. Every other term keeps its original
signed-window charge, as do all bands after the first 46.
-/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Twice
open Finset _root_.CollatzLocal _root_.CollatzLocal.Five CollatzPosDens
open Hulls Tail NoiseRaw
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Variation.Crest
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32000
variable {r : ℕ}

def relaxed : Datum := { datum 20 with sigma := 195000 }

private theorem refund (l : NoiseRaw.Row) (r : ℕ) :
    TwiceRaw.refund l r 61 = ∑ i ∈ slots r, PremiumRaw.charge l r i := by
  rw [slots,sum_image (idx_inj r)]
  suffices ∀ n, TwiceRaw.refund l r n =
      ∑ j ∈ range n, PremiumRaw.charge l r (TwiceRaw.idx r j) from this _
  intro n
  induction n with
  | zero => simp [TwiceRaw.refund]
  | succ n ih => rw [TwiceRaw.refund,ih,sum_range_succ]

private theorem spend (l : NoiseRaw.Row) (r : ℕ) :
    TwiceRaw.spend l r 61 = ∑ i ∈ slots r, TwiceRaw.charge l r i := by
  rw [slots,sum_image (idx_inj r)]
  suffices ∀ n, TwiceRaw.spend l r n =
      ∑ j ∈ range n, TwiceRaw.charge l r (TwiceRaw.idx r j) from this _
  intro n
  induction n with
  | zero => simp [TwiceRaw.spend]
  | succ n ih => rw [TwiceRaw.spend,ih,sum_range_succ]

private theorem settle {J R : Finset ℕ} {f p : ℕ → ℝ} {u v : ℕ → ℕ}
    {a b L : ℕ} (hs : J ⊆ R)
    (h₀ : ∀ i ∈ R, f i ≤ (u i:ℝ) / 10^9)
    (h₁ : ∀ i ∈ J, f i ≤ ((v i:ℝ)+(L:ℝ)*p i^2) / 10^9)
    (h₂ : (∑ i ∈ J, p i^2) ≤ 9/2) (h₃ : (∑ i ∈ R, u i) ≤ a)
    (h₄ : 2*(a + ∑ i ∈ J, v i) + 9*L ≤ 2*(b + ∑ i ∈ J, u i)) :
    (∑ i ∈ R, f i) ≤ (b:ℝ)/10^9 := by
  have hv : 2*((a:ℝ) + ∑ i ∈ J, (v i:ℝ)) + 9*(L:ℝ) ≤
      2*((b:ℝ) + ∑ i ∈ J, (u i:ℝ)) := by exact_mod_cast h₄
  have hu : (∑ i ∈ R, (u i:ℝ)) ≤ a := by exact_mod_cast h₃
  have hp := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) L)
  have hleft := sum_le_sum (s:=R \ J) (fun i hi => h₀ i (mem_sdiff.mp hi).1)
  have hright := sum_le_sum h₁
  rw [← sum_div] at hleft
  rw [← sum_div,sum_add_distrib,← mul_sum] at hright
  rw [← sum_sdiff hs] at hu ⊢
  linarith only [hp,hleft,hright,hu,hv]

theorem tested (h : Ramp.Weighted (9/2)) (hc : ArcCover) (hr : r < 46) :
    Allowance.Test r (line (recordAt set20 r)) ((TwiceRaw.price r:ℝ)/10^9) := by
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
  have hz : 2*(PremiumRaw.price r+TwiceRaw.spend l r 61)+9*TwiceRaw.dual r ≤
      2*(TwiceRaw.price r+TwiceRaw.refund l r 61) := (TwiceRaw.rates r hr).2.2
  have hv : TwiceRaw.spend l r 61 < 10^11 := (TwiceRaw.rates r hr).2.1
  rw [spend,refund] at hz
  rw [spend] at hv
  refine ⟨fun i hi h0 => ((hp i hi).1.ne' h0).elim,?_⟩
  refine settle (covers hr) (fun i hi => (hp i hi).2) ?_ (shared h hr ha hb hx) ht hz
  intro i hi
  have hcost := (single_le_sum (fun j _ => Nat.zero_le (TwiceRaw.charge l r j)) hi).trans_lt hv
  have hslot := slot_joint (r:=r) (a:=a) (x:=x) (i:=i) hc hr ha hb hx hi
  have hs := slot_price hr l i hcost (norm_nonneg _) hslot
  rw [← congrFun eq i] at hs
  exact hs

theorem early_sum (n : ℕ) :
    (TwiceRaw.early n:ℝ) =
      ∑ i ∈ range n, (TwiceRaw.price i:ℝ)*(recordAt set20 i).cap := by
  induction n with
  | zero => simp [TwiceRaw.early]
  | succ n ih => rw [TwiceRaw.early,Nat.cast_add,ih,sum_range_succ,Nat.cast_mul]

theorem early_bound (hw : Ramp.Weighted (9/2)) : ∑ i ∈ range 46, debit (datum 20) i ≤ (TwiceRaw.early 46:ℝ)/10^33 := by
  rw [early_sum,sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  have hv : 0 < (TwiceRaw.price i:ℝ)/10^9 :=
    div_pos (Nat.cast_pos.mpr (TwiceRaw.rates i hi).1) (by norm_num)
  exact (Allowance.priced_row (Fluctuation.covers (Or.inl rfl)) paid20 (by unfold steps;omega) hv
    (tested hw _root_.CollatzLocal.Narrow.Trace.arc_cover hi)).trans_eq (by ring)

theorem budget (hw : Ramp.Weighted (9/2)) : Budget relaxed := by
  let d := datum 20
  have hd := Fluctuation.covers (j:=20) (Or.inl rfl)
  have h : (TwiceRaw.early 46:ℝ) + ((AnchorRaw.reserve set20 26:ℝ) +
      (3446^2+885^2+400^2)*10^15)*10^6 ≤ (195000:ℝ)^2 * 10^21 := by
    exact_mod_cast TwiceRaw.fit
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
  change (∑ i ∈ range (46+26+1+1+1), debit d i) ≤ ((195000:ℝ)/10^6)^2
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_add]
  have hm := Allowance.reserve_bound hd paid20 both_middle.1 Allowance.both_high.1
  have hl := early_bound hw
  change ∑ i ∈ range 46, debit d i ≤ _ at hl
  change ∑ i ∈ range 26, debit d (46+i) ≤ _ at hm
  linarith only [hl,hm,e72,e73,e74,h]

theorem noise (hw : Ramp.Weighted (9/2)) : Noise relaxed := by
  refine noise_of_bands (d:=relaxed) (rows_checked 20 (by decide)) ?_
  exact ⟨steps,mesh,stop,schedule.1.trans (by decide +kernel),schedule.2.1,
    fun i hi => (schedule.2.2 i hi).1.le,
    fun i hi => (schedule.2.2 i hi).2.2.2.1,budget hw⟩

#print axioms tested
#print axioms early_bound
#print axioms budget
#print axioms noise
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Twice
end
