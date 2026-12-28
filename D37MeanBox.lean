module
public import D37MeanBands
public import D37MeanEnd
public import D37MeanCoarse

/-! Read the two time-dependent child minima for any retained count.
Unused entries get zero and all terminal counts receive their prices. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open _root_.CollatzLocal.Batch Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

variable {t c i j q b : ℕ}

theorem grid_ok (hc : c < M) : Coarse c := by simpa using cells c hc

theorem raw_value (hl : 67 ≤ t) (ht : t < 588) (hw : w1 q ≤ 2) (hp : p0 q+p1 q ≤ W)
    (hlow : 2*skip t ≤ i) (hi : i < width t) :
    digit (raw (actual (t+1)) t q) i % cap =
    linear (p0 q) (p1 q)
      (bandAt t (c0 q) (w0 q) (i-2*skip t))
      (bandAt t (c1 q) (w1 q) (i+2*(1-skip t))) / 2^24 := by
  let n := width t+2
  let u := band (actual (t+1)) (guard t) (c0 q) (w0 q)
  let v := band (actual (t+1)) (guard t) (c1 q) (w1 q)
  have h0 : w0 q ≤ 2 := (Nat.mod_lt _ (by decide : 0 < 2)).le
  let x := u <<< (64*(2*skip t))
  let y := v >>> (64*(2*(1-skip t)))
  obtain ⟨_,_,_,hn⟩ := extras hl ht
  have hu : u < base^width (t+1) := (band_le ..).trans_lt (state_lt (by omega : 67 ≤ t+1) _)
  have hv : v < base^n := (band_le ..).trans_lt ((state_lt (by omega : 67 ≤ t+1) _).trans_le
    (Nat.pow_le_pow_right base_pos (by unfold n; omega)))
  have hfx : Small n (digit x) :=
    shift_small (band_small hl ht (c0 q) h0) n _
  have hfy : Small n (digit y) := by
    intro r _
    unfold y v
    rw [shift_right]
    exact band_small hl ht _ hw _
  have hc := credit_eq hp hfx hfy (show i<n by unfold n;omega)
  rw [vec_digit (show x < base^n from shift_bound hu hn),vec_digit (right_bound hv _),
    show Batch.mask n = guard t from (eq_guard t).symm] at hc
  unfold x y u v at hc
  conv_rhs at hc =>
    rw [shift_left,ite_eq_right (by omega),shift_right,band_get hl ht _ h0 (by omega),
      band_get hl ht _ hw (by omega)]
  rw [show 64*(2*skip t) = 128*skip t by omega,
    show 64*(2*(1-skip t)) = 128*(1-skip t) by omega] at hc
  exact hc

def atCount (b t j c : ℕ) := if j<first t then 0 else digit (actual t c) (2*(j-first t)+b)

theorem at_outside (b t j : ℕ) (hc : M ≤ c) : atCount b t j c = 0 := by
  simp only [atCount,outside hc,digit,Nat.zero_div,Nat.zero_mod,ite_self]

theorem above_limit (hl : 67 ≤ t) (hu : limit t ≤ j) (b c : ℕ) : atCount b t j c = 0 := by
  unfold atCount
  split
  · rfl
  exact digit_above (state_lt hl c) (by unfold width;omega)

theorem stops : ∀ i < 315, 37 ≤ i → Settle.tick i < 588 := by decide +kernel

theorem schedule : ∀ i < 588, 67 ≤ i → skip i = 1 → Settle.tick (first i) = i := by
  decide +kernel

theorem date (j : ℕ) : stage j = Settle.tick j := by rw [stage,Settle.tick,Nat.log2_eq_log_two]

theorem paid (hb : b < 2) (hj : 37 ≤ j) (hJ : j < 332) (hc : c<M) :
    atCount b (stage j) j c = Settle.cash (upper b) j := by
  have hl : 67 ≤ stage j := by unfold stage;omega
  rcases lt_or_ge j 315 with hj'|hj'
  · have ht : stage j < 588 := by rw [date]; exact stops j hj' hj
    have he := regime j hj' hj
    rw [← date] at he
    have hs : skip (stage j) = 1 := by rw [skip,he.1,he.2,Nat.add_sub_cancel_left]
    have hsize := (extras hl ht).2.1
    rw [atCount,he.1,ite_eq_right (by omega),Nat.sub_self,Nat.mul_zero,Nat.zero_add,
      state_get hl ht hc (by omega : b < width (stage j)),delta,
      ite_eq_left (by omega),he.1]
  have he : ∀ u : ℕ, u = 311 ∨ u = 314 → ∀ k < 17, Settle.cash u (315+k) = 0 := by
    intro u hu
    rcases hu with rfl|rfl <;> decide +kernel
  have hup : upper b = 311 ∨ upper b = 314 := by unfold upper;split <;> simp
  have ha := he _ hup (j-315) (by omega)
  rw [Nat.add_sub_of_le hj'] at ha
  rw [ha]
  exact above_limit hl ((min_le_left _ _).trans hj') b c

def child0 (b t j c : ℕ) := min4 (atCount b (t+1) j) (c0 (grid c)) (w0 (grid c))
def child1 (b t j c : ℕ) := min4 (atCount b (t+1) (j+1)) (c1 (grid c)) (w1 (grid c))

theorem propagate (hb : b < 2) (hl : 67 ≤ t) (ht : t < stage j) (hc : c < M) :
    atCount b t j c ≤ linear (p0 (grid c)) (p1 (grid c)) (child0 b t j c) (child1 b t j c) / 2^24 := by
  by_cases hp : j < limit t
  swap
  · rw [above_limit hl (le_of_not_gt hp)]
    exact Nat.zero_le _
  by_cases hj : j < first t
  · rw [atCount,ite_eq_left hj]
    exact Nat.zero_le _
  have hj' : j < 315 := hp.trans_le (min_le_left ..)
  have h37 : 37 ≤ j := by
    have h : ∀ i < 616, 37 ≤ first i := by decide +kernel
    by_cases hu : t < 616
    · exact (h _ hu).trans (by omega)
    have h := (stage_mono (show j≤332 by omega)).trans Settle.room.le
    omega
  have hu : t < 588 := ht.trans (by rw [date]; exact stops j hj' h37)
  obtain ⟨hs,_,h1,_⟩ := extras hl hu
  have hsafe : first (t+1) ≤ j := by
    by_contra! h
    have he := schedule t hu hl (by omega)
    rw [show first t=j by omega,←date] at he
    omega
  let i := 2*(j-first t)+b
  have hi : i<width t := by unfold i width; omega
  have hw : 2*skip t ≤ i := by unfold i;omega
  obtain ⟨_,hq,hw1,_⟩ := grid_ok hc
  rw [atCount,ite_eq_right hj,state_get hl hu hc hi,delta,ite_eq_right (not_lt.mpr hw),
    raw_value hl hu hw1 hq hw hi]
  have ha : i-2*skip t = 2*(j-first (t+1))+b := by unfold i;omega
  have he : i+2*(1-skip t) = 2*(j+1-first (t+1))+b := by unfold i;omega
  have hfun (k : ℕ) (hk : first (t+1) ≤ k) : atCount b (t+1) k =
      (fun c => digit (actual (t+1) c) (2*(k-first (t+1))+b)) := by
    funext x
    rw [atCount,ite_eq_right (not_lt.mpr hk)]
  rw [ha,he,child0,child1,hfun j hsafe,hfun (j+1) (by omega)]
  exact le_rfl

#print axioms raw_value
#print axioms paid
#print axioms propagate
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
