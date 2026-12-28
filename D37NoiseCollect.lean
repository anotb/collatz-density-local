module
public import D37NoiseAmount
public import D37NoiseRaw
public import D37NoiseEnvelope

/-! Relate the packed integer test to the variance debit for a band.
No evaluation of trigonometric functions is used in this step. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset Calendar.Digits _root_.CollatzLocal
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 9000

theorem poly_eq (b k n z : ℕ) :
    NoiseRaw.poly b k n z = polynomial 160 b k n z := by
  induction k generalizing n z with
  | zero => rw [NoiseRaw.poly,polynomial]
  | succ k ih => simp only [NoiseRaw.poly,polynomial,ih]

theorem value_eq (n : ℕ) : NoiseRaw.value n = Fluctuation.code (188+n) := by
  rw [Fluctuation.code,Nat.add_sub_cancel_left]
  rfl

theorem entry_eq (n : ℕ) : NoiseRaw.entry n = seed 188 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [NoiseRaw.entry,seed,ih,value_eq]
    rfl

theorem read_eq (x q b : ℕ) (hb : 0 < b) : read b q x = x/b^q%b := by
  have he : x%b^q + b^q*(x%b^(q+1)/b^q) = x%b^(q+1) := by
    have ht := Nat.mod_add_div (x%b^(q+1)) (b^q)
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow b (Nat.le_succ q))] at ht
    exact ht
  rw [Calendar.Digits.read,Calendar.Digits.band,← he,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by positivity),
    pow_succ,Nat.mod_mul_right_div_self]

set_option exponentiation.threshold 3205000 in
theorem inner_eq (d : Datum) (hl : d.lo = 188) (s z : ℕ) :
    NoiseRaw.inner (d.hi+1-d.lo) s z = amount d s z := by
  rw [amount,read_eq _ 1391 base (by unfold base; positivity),NoiseRaw.inner,poly_eq,entry_eq,
    Nat.shiftRight_eq_div_pow,pow_mul,startCode,hl]
  rfl

def line (r : NoiseRaw.Row) : Line := ⟨r.offsets,r.slopes,r.cap⟩

theorem exact_payment {d : Datum} (hd : validCell d) (hl : d.lo = 188)
    (r : ℕ) (hr : stop r ≤ 2000) (l : NoiseRaw.Row) (hs : l.delay = stop r)
    (hp : NoiseRaw.Paid (d.hi+1-d.lo) l) :
    (bank r (line l)).toll (slicePrice d r) ≤ (l.cap:ℝ)/10^24 := by
  unfold NoiseRaw.Paid NoiseRaw.sumRow at hp
  rw [hs,poly_eq,inner_eq d hl] at hp
  have h : (10:ℝ)^24 * ((total l.offsets:ℝ)*(10^9*2^(stop r))+
      751*(amount d (stop r) l.slopes:ℝ)) ≤ (l.cap:ℝ)*2^80*(10^9*2^(stop r)) :=
    by exact_mod_cast hp
  refine (affine d r (line l)).trans ?_
  have hi (i : ℕ) : deposited d (stop r) i = income d (stop r) i := deposited_eq hd hr i
  rw [total_eq,amount_eq hd hr,Nat.cast_sum,Nat.cast_sum] at h
  simp only [line,hi,sum_add_distrib,← mul_div_assoc,← sum_div,
    mul_left_comm (_:ℝ) (751:ℝ),← mul_sum]
  simp only [Nat.cast_mul] at h
  field_simp
  linarith only [h]

#print axioms poly_eq
#print axioms entry_eq
#print axioms inner_eq
#print axioms exact_payment
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
