module

public import D37SeedWord
public import D37SeedProof
public import D37VisitDigits

/-! Base 2^196 arithmetic with independent 132-bit values. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Peel
open Finset

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def pack (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * B^i
def lane (i x : ℕ) := (x >>> (196*i)) % B
def Bounded (n : ℕ) (f : ℕ → ℕ) := ∀ i < n, f i < B

theorem B_pos : 0 < B := by decide +kernel
theorem BH : H*2 = B := by decide +kernel
theorem LH : L < H := by decide +kernel
theorem HB : H < B := by decide +kernel
theorem LB : L < B := LH.trans HB

variable {n i x y : ℕ} {f g : ℕ → ℕ}

theorem packed_lt (h : Bounded n f) : pack n f < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h0 := ih fun i hi => h i (by omega)
    rw [pack,sum_range_succ,pow_succ']
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right (B^n) (h n (by omega)))
    rw [Nat.succ_mul,add_comm]
    exact Nat.add_lt_add_left h0 _

theorem lane_read (h : Bounded n f) (hi : i < n) : lane i (pack n f) = f i := by
  have hr : pack n f % B^(i+1) = pack (i+1) f := by
    induction n, hi using Nat.le_induction with
    | base => exact Nat.mod_eq_of_lt (packed_lt h)
    | succ n hn ih =>
      have e : pack (n+1) f = pack n f + B^n * f n := by
        rw [pack,sum_range_succ,pack,mul_comm (f n)]
      have hd : B^(i+1) ∣ B^n*f n := dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _
      rw [e,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]
      exact ih fun k hk => h k (by omega)
  have h0 : pack i f < B^i := packed_lt fun j hj => h j (by omega)
  rw [lane,Nat.shiftRight_eq_div_pow,pow_mul,show (2:ℕ)^196 = B from rfl,
    ← Nat.mod_mul_right_div_self,← pow_succ,hr]
  have hs : pack (i+1) f = pack i f + B^i*f i := by
    rw [pack,sum_range_succ,pack,mul_comm (f i)]
  rw [hs,Nat.add_mul_div_left _ _ (pow_pos B_pos i),Nat.div_eq_of_lt h0,Nat.zero_add]

theorem ext_lane (hx : x < B^n) (hy : y < B^n)
    (h : ∀ i < n, lane i x = lane i y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 196*n
  · have h0 : k / 196 < n := by omega
    have ht := congrArg (fun u : ℕ => u.testBit (k%196)) (h _ h0)
    have he : 196*(k/196)+k%196=k := Nat.div_add_mod _ _
    simpa only [lane,B,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      decide_eq_true (by omega : k%196<196),Bool.true_and,he] using ht
  have hp : B^n ≤ 2^k := by
    rw [B,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (hx.trans_le hp),Nat.testBit_lt_two_pow (hy.trans_le hp)]

theorem pack_and (hf : Bounded n f) (hg : Bounded n g) :
    pack n f &&& pack n g = pack n (fun i => f i &&& g i) := by
  have hb : Bounded n (fun i => f i &&& g i) :=
    fun i hi => lt_of_le_of_lt Nat.and_le_left (hf i hi)
  refine ext_lane (lt_of_le_of_lt Nat.and_le_left (packed_lt hf)) (packed_lt hb) ?_
  intro i hi
  have he (a b : ℕ) : lane i (a &&& b) = lane i a &&& lane i b := by
    rw [lane,lane,lane,B,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
  rw [he,lane_read hf hi,lane_read hg hi,lane_read hb hi]

theorem pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  simp only [pack,add_mul,sum_add_distrib]

theorem pack_sub (h : ∀ i < n, g i ≤ f i) :
    pack n f - pack n g = pack n (fun i => f i - g i) := by
  have he : pack n (fun i => f i-g i) + pack n g = pack n f := by
    rw [pack_add,pack,pack]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.sub_add_cancel (h i (mem_range.mp hi))]
  rw [← he,Nat.add_sub_cancel]

theorem pack_mul (a n : ℕ) (f : ℕ → ℕ) :
    a*pack n f = pack n (fun i => a*f i) := by
  simp only [pack,mul_sum,mul_assoc]

theorem pack_const (c n : ℕ) : c*rep n = pack n (fun _ => c) := by
  change c*Calendar.Digits.geo B n = _
  rw [Calendar.Digits.geo_eq (by decide +kernel : 1 < B),mul_sum,pack]

theorem progression_eq (n : ℕ) : progression n = pack n id := by
  have hh (m : ℕ) : pack m id * (B-1) + rep m + B^m = m*B^m + 1 := by
    have hb := B_pos
    induction m with
    | zero => simp [pack,rep]
    | succ m ih =>
      have hp : pack (m+1) id = pack m id + m*B^m := by rw [pack,pack,sum_range_succ]; rfl
      have hr : rep (m+1) = rep m + B^m := by
        change Calendar.Digits.geo B (m+1) = Calendar.Digits.geo B m + B^m
        rw [Calendar.Digits.geo_eq (by decide +kernel : 1 < B),sum_range_succ,
          Calendar.Digits.geo_eq (by decide +kernel : 1 < B)]
      rw [hp,hr,pow_succ,Nat.add_mul,Nat.mul_sub (m*B^m) B 1,Nat.mul_one (m*B^m)]
      have hle : m*B^m ≤ m*B^m*B := Nat.le_mul_of_pos_right _ hb
      have ht := Nat.sub_add_cancel hle
      linarith only [ih,ht]
  cases n with
  | zero => norm_num [progression,rep,pack,B]
  | succ n =>
    have h := hh (n+1)
    rw [Nat.succ_mul] at h
    have he : n*B^(n+1)+1-rep (n+1) = pack (n+1) id * (B-1) := by omega
    rw [progression,Nat.add_sub_cancel,he,Nat.mul_div_cancel _ (by decide +kernel : 0<B-1)]

theorem start_eq (n a d : ℕ) : start n a d = pack n (fun i => a+d*i) := by
  rw [start,pack_const,progression_eq,pack_mul,pack_add]
  rfl

def shift (n m : ℕ) (f : ℕ → ℕ) (i : ℕ) := if m+i < n then f (m+i) else 0

theorem pack_shift (hf : Bounded n f) (m : ℕ) :
    pack n f >>> (196*m) = pack n (shift n m f) := by
  have ht : Bounded n (shift n m f) := by
    intro i _
    unfold shift
    split
    · next hi => exact hf _ hi
    exact B_pos
  have hle : pack n f >>> (196*m) ≤ pack n f := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_self _ _
  refine ext_lane (hle.trans_lt (packed_lt hf)) (packed_lt ht) ?_
  intro i hi
  rw [lane_read ht hi,lane,← Nat.shiftRight_add,← Nat.mul_add]
  change lane (m+i) (pack n f) = shift n m f i
  rw [shift]
  split
  · next h => exact lane_read hf h
  next h =>
    have hp : pack n f < B^(m+i) :=
      (packed_lt hf).trans_le (Nat.pow_le_pow_right B_pos (by omega))
    rw [lane,Nat.shiftRight_eq_div_pow,pow_mul,show (2:ℕ)^196 = B from rfl,Nat.div_eq_of_lt hp,Nat.zero_mod]

def shrink (k x : ℕ) := (H+x-3^k*(x &&& (H-x))) &&& (L-1)
def erase : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x => erase k (shrink k x)

theorem shrink_bound (k x : ℕ) : shrink k x < L := by
  rw [shrink,L,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

theorem erase_bound {x : ℕ} (hx : x < L) (j : ℕ) : erase j x < L := by
  induction j generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (shrink_bound k x)

theorem turn_eq (hf : ∀ i < n, f i < L) {j : ℕ} (hj : j ≤ 37) :
    turn n j (pack n f) = pack n (fun i => shrink j (f i)) := by
  have hn : Bounded n f := fun i hi => (hf i hi).trans LB
  have hp : ∀ i < n, f i ≤ H := fun i hi => (hf i hi).le.trans LH.le
  have hh : Bounded n (fun i => H-f i) := fun _ _ => lt_of_le_of_lt (Nat.sub_le _ _) HB
  have hq (i : ℕ) (hi : i < n) : 3^j*(f i &&& (H-f i)) ≤ H+f i :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) hj)
      (Nat.and_le_left.trans (hf i hi).le)).trans
        ((by decide +kernel : 3^37 * L ≤ H).trans (Nat.le_add_right _ _))
  have ht : Bounded n (fun i => H+f i-3^j*(f i &&& (H-f i))) := by
    intro i hi
    have h0 := (hf i hi).trans LH
    have h1 : H+f i < B := by rw [← BH]; omega
    exact lt_of_le_of_lt (Nat.sub_le _ _) h1
  have hl : Bounded n (fun _ => L-1) := fun _ _ => lt_of_le_of_lt (Nat.sub_le _ _) LB
  rw [turn,pack_const,pack_const,pack_add,pack_sub hp,pack_and hn hh,pack_mul,pack_sub hq,
    pack_and ht hl]
  rfl

theorem peel_eq (hf : ∀ i < n, f i < L) {j : ℕ} (hj : j ≤ 38) :
    peel n j (pack n f) = pack n (fun i => erase j (f i)) := by
  induction j generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [peel,turn_eq hf (by omega)]
    exact ih (fun _ _ => shrink_bound _ _) (by omega)

def mark (j a d i : ℕ) := L &&& (L-erase j (a+d*i))

theorem flags_eq {j a d : ℕ} (hj : j ≤ 38) (h : ∀ i < n, a+d*i < L) :
    flags n j a d = pack n (mark j a d) := by
  have hx : ∀ i < n, erase j (a+d*i) ≤ L :=
    fun i hi => (erase_bound (h _ hi) _).le
  have hr : Bounded n (fun i => L-erase j (a+d*i)) :=
    fun _ _ => lt_of_le_of_lt (Nat.sub_le _ _) LB
  dsimp only [flags]
  rw [start_eq,peel_eq h hj,pack_const,pack_sub hx,
    pack_and (show Bounded n (fun _ => L) from fun _ _ => LB) hr]
  rfl

def window (n s k : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  ∑ t ∈ range k, shift n (s*t) f i

theorem sums_eq (hf : Bounded n f) (s k : ℕ) :
    sums (pack n f) s k = pack n (window n s k f) := by
  induction k with
  | zero => simp [sums,pack,window]
  | succ k ih =>
    rw [sums,ih,pack_shift hf,pack_add]
    apply congrArg (pack n)
    funext i
    rw [window,window,sum_range_succ]

theorem window_le (hf : ∀ i < n, f i ≤ L) (s i : ℕ) :
    window n s 41 f i ≤ 41*L := by
  have h1 (t : ℕ) (_ : t ∈ range 41) : shift n (s*t) f i ≤ L := by
    unfold shift
    split
    · next h => exact hf _ h
    exact Nat.zero_le _
  simpa only [sum_const,card_range,smul_eq_mul,window] using (sum_le_sum h1)

theorem test_bound {j a d s p : ℕ} (hj : j ≤ 38) (hp : p ≤ 41)
    (h : ∀ i < n, a+d*i < L) (ht : test n j a d s p = true) (hi : i < n) :
    window n s 41 (mark j a d) i ≤ p*L := by
  let f := mark j a d
  have hm : ∀ i < n, f i ≤ L := fun _ _ => Nat.and_le_left
  have hmf : Bounded n f := fun t ht => (hm t ht).trans_lt LB
  have hb : H+41*L < B := by decide +kernel
  have hc : 41*L ≤ H := by decide +kernel
  have ha : ∀ i < n, window n s 41 f i ≤ H+p*L :=
    fun t _ => (window_le hm s t).trans (hc.trans (Nat.le_add_right _ _))
  have hy : Bounded n (fun i => H+p*L-window n s 41 f i) := by
    intro t _
    exact lt_of_le_of_lt ((Nat.sub_le _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right L hp) _)) hb
  have hs : Bounded n (fun _ => H) := fun _ _ => HB
  dsimp only [test] at ht
  rw [beq_iff_eq,flags_eq hj h,pack_const,pack_const,sums_eq hmf,pack_sub ha,pack_and hs hy] at ht
  have hg : Bounded n (fun i => H &&& (H+p*L-window n s 41 f i)) :=
    fun _ _ => lt_of_le_of_lt Nat.and_le_left HB
  have he := congrArg (lane i) ht
  rw [lane_read hg hi,lane_read hs hi] at he
  have hi' : H ≤ H+p*L-window n s 41 f i := he.symm.le.trans Nat.and_le_right
  change window n s 41 f i ≤ p*L
  have hH : 0 < H := by decide +kernel
  omega

#print axioms packed_lt
#print axioms lane_read
#print axioms pack_and
#print axioms start_eq
#print axioms peel_eq
#print axioms test_bound

end CollatzLocal.Narrow.DensityRoute.Port.Seed.Peel
end
