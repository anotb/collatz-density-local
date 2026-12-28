module
public import D37MeanLink
public import Level.Five.GateBatchMove

/-! In 64-bit lanes the higher half of a comparison word records the sign.
All arithmetic below is on natural numbers. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open _root_.CollatzLocal.Batch Finset
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

variable {n k t A B : ℕ} {f g : ℕ → ℕ}

theorem eq_mid : mid = high := by decide +kernel
theorem eq_x : X = base := by decide +kernel
theorem eq_reps (n : ℕ) : reps n = repeatOnes n := by rw [reps,eq_x];rfl
theorem eq_guard (t : ℕ) : guard t = Batch.mask (width t+2) := by
  rw [guard,eq_reps,eq_mid,Nat.mul_comm];rfl

def Small (n : ℕ) (f : ℕ → ℕ) := ∀ i < n, f i < cap
theorem cap_lt : cap < high := by decide +kernel
theorem Small.clean (hs : Small n f) : Clean n f := fun i hi => (hs i hi).trans cap_lt
theorem Small.fits (hs : Small n f) : Fits n f := hs.clean.fits

theorem less_eq (hf : Small n f) (hg : Small n g) :
    less (Batch.mask n) (vec n f) (vec n g) = vec n (fun i => min (f i) (g i)) := by
  let r i := high+f i-g i
  let b i := if g i ≤ f i then 1 else 0
  have hr : Fits n r := by
    intro i hi
    have := hf.clean i hi
    dsimp [r]
    rw [twice]
    omega
  have hlo (i : ℕ) (hi : i<n) : g i ≤ high+f i :=
    (hg.clean i hi).le.trans (Nat.le_add_right ..)
  have he : Batch.mask n + vec n f - vec n g = vec n r := by
    rw [mask_eq,vec_sum,vec_diff hlo]
  have ht : (vec n r &&& Batch.mask n) >>> 63 = vec n b := by
    have he' : vec n r &&& Batch.mask n = high*vec n b := by
      rw [mask_eq,vec_mask hr (const_fits (by decide : high<base)),vec_mul]
      apply vec_congr
      intro i hi
      rw [top_bit (hr i hi)]
      have h : 0 < high := by decide
      simp only [b,r]
      split_ifs <;> omega
    rw [he',Nat.shiftRight_eq_div_pow,← high_two,Nat.mul_div_cancel_left _ (by decide)]
  have hm : Fits n (fun i => (high-1)*b i) := by
    intro i _
    dsimp [b]
    split <;> decide
  have hl : vec n r &&& (vec n b*(high-1)) = vec n (fun i => f i-g i) := by
    rw [Nat.mul_comm (vec n b),vec_mul,vec_mask hr hm]
    apply vec_congr
    intro i hi
    have h0 := hf.clean i hi
    have h1 := hg.clean i hi
    dsimp [b]
    split
    · next h =>
      rw [Nat.mul_one, high_two, Nat.and_two_pow_sub_one_eq_mod, ← high_two]
      rw [show r i= (f i-g i)+high by unfold r;omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : f i-g i < high)]
    rw [Nat.mul_zero,Nat.and_zero,Nat.sub_eq_zero_of_le (by omega)]
  simp only [less,he,ht,eq_mid,hl]
  rw [vec_diff (show ∀ i < n, f i-g i ≤ f i from fun _ _ => Nat.sub_le ..)]
  exact vec_congr (fun i _ => by omega)

theorem small_min (hf : Small n f) (g : ℕ → ℕ) : Small n (fun i => min (f i) (g i)) :=
  fun i hi => lt_of_le_of_lt (min_le_left _ _) (hf i hi)

def linear (p q x y : ℕ) := p*x + q*y + (W-p-q)*min x y

theorem linear_lt {p q x y : ℕ} (hp : p+q ≤ W) (hx : x < cap) (hy : y < cap) :
    linear p q x y < 2^24 * cap := by
  have hh : p+q+(W-p-q) = W := by omega
  refine lt_of_le_of_lt (b:=(p+q+(W-p-q))*cap) ?_ (by rw [hh]; decide +kernel)
  rw [linear,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hx.le)
    (Nat.mul_le_mul_left _ hy.le)) (Nat.mul_le_mul_left _ ((min_le_left x y).trans hx.le))

theorem raw_lt {p q x y : ℕ} (hp : p+q ≤ W) (hx : x < cap) (hy : y < cap) :
    linear p q x y / 2^24 < cap :=
  (Nat.div_lt_iff_lt_mul (by decide : 0<2^24)).mpr
    (by rw [Nat.mul_comm];exact linear_lt hp hx hy)

theorem shift24 (A i : ℕ) : digit (A >>> 24) i % cap = digit A i / 2^24 % cap := by
  rw [digit,digit,Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    Nat.mul_comm (2^24), ← Nat.div_div_eq_div_mul, Nat.mod_mod_of_dvd _
      (by decide +kernel : cap ∣ base)]
  have he : base = 2^24*2^40 := by decide +kernel
  generalize A/base^i = z
  rw [he,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (by decide +kernel : cap ∣ 2^40)]

theorem credit_eq {p q : ℕ} (hp : p+q ≤ W) (hf : Small n f) (hg : Small n g)
    {i : ℕ} (hi : i<n) :
    digit (credit (Batch.mask n) p q (vec n f) (vec n g)) i % cap =
      linear p q (f i) (g i) / 2^24 := by
  let a i := linear p q (f i) (g i)
  have h : Fits n a := fun i hi => (linear_lt hp (hf i hi) (hg i hi)).trans
    (by decide +kernel : 2^24 * cap < base)
  have he : credit (Batch.mask n) p q (vec n f) (vec n g) = vec n a >>> 24 := by
    simp only [credit,less_eq hf hg,vec_mul,vec_sum]
    rfl
  rw [he,shift24,digit_vec h hi,Nat.mod_eq_of_lt (raw_lt hp (hf i hi) (hg i hi))]

#print axioms less_eq
#print axioms credit_eq
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
