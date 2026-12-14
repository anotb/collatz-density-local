module

public import Level.Count.Base.GateBatchFields
public import Level.Count.Tree.TreeBits
public import Level.Count.Tree.TreeSmall

/-!
# Reading equally spaced entries of a packed integer

In base 2^64 a gather begins with one lane in every a. Each successive
mask moves a pair of consecutive blocks together. Doubling block length
at each step makes the number of operations logarithmic in the packet size.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Pack

open CollatzLocal.Batch

variable {a b n i j l k x y : ℕ}

theorem join_eq (n x y : ℕ) : join n x y = x + base ^ n * y := by
  rw [join,Nat.shiftLeft_eq,pow_mul,← base_two,mul_comm y]

theorem digit_join_left (hi : i < n) : digit (join n x y) i = digit x i := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ n from hi)
  rw [join_eq,hu,pow_add,pow_succ,mul_assoc,mul_assoc,digit,digit,
    Nat.add_mul_div_left _ _ (Nat.pow_pos base_pos),Nat.add_mul_mod_self_left]

theorem digit_join_right (hx : x < base ^ n) (i : ℕ) :
    digit (join n x y) (n+i) = digit y i := by
  rw [join_eq,digit,digit,pow_add,← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.pow_pos base_pos), Nat.div_eq_of_lt hx,zero_add]

theorem join_lt (hx : x < base ^ n) (hy : y < base ^ n) :
    join n x y < base ^ (n+n) := by
  have h := Nat.mul_le_mul_left (base ^ n) (show y+1 ≤ base ^ n from hy)
  rw [Nat.mul_add,mul_one] at h
  rw [join_eq,pow_add]
  omega

private theorem bands_lt (ha : 2 ≤ a) (b l : ℕ) :
    bands a b l < base ^ (a * b * 2 ^ l) := by
  induction l with
  | zero =>
    rw [bands,bound_pow,pow_zero,mul_one]
    have hl : 0 < base ^ b := Nat.pow_pos base_pos
    exact (show base ^ b - 1 < base ^ b by omega).trans_le
      (Nat.pow_le_pow_right base_pos (Nat.le_mul_of_pos_left b (by omega)))
  | succ l ih =>
    rw [bands,pow_succ,← mul_assoc,mul_two]
    exact join_lt ih ih

private theorem digit_first (j b : ℕ) :
    digit (bound b - 1) j = if j < b then base - 1 else 0 := by
  rw [bound_pow]
  split
  next h =>
    have hh : base ^ b - 1 = vec b (fun _ => base - 1) := by
      rw [← copies,ones,← series,Nat.add_sub_cancel]
    rw [hh]
    exact digit_vec (const_fits (by decide)) h
  next h =>
    have hh : base ^ b ≤ base ^ j := Nat.pow_le_pow_right base_pos (by omega)
    have hp : 0 < base ^ b := Nat.pow_pos base_pos
    rw [digit,Nat.div_eq_of_lt (by omega : base ^ b - 1 < base ^ j),Nat.zero_mod]

theorem digit_bands (ha : 2 ≤ a) (hi : i < 2 ^ l) (hj : j < a * b) :
    digit (bands a b l) (a * b * i + j) = if j < b then base - 1 else 0 := by
  induction l generalizing i with
  | zero =>
    rw [pow_zero] at hi
    rw [show i = 0 by omega,mul_zero,zero_add,bands,digit_first]
  | succ l ih =>
    rw [bands]
    rcases lt_or_ge i (2 ^ l) with h | h
    · have hl := Nat.mul_le_mul_left (a * b) (show i+1 ≤ 2 ^ l from h)
      rw [Nat.mul_succ] at hl
      rw [digit_join_left (by omega)]
      exact ih h
    · rw [pow_succ,mul_two] at hi
      have he : a * b * i + j = a * b * 2 ^ l + (a * b * (i - 2 ^ l) + j) := by
        rw [← add_assoc,← mul_add,Nat.add_sub_of_le h]
      rw [he,digit_join_right (bands_lt ha b l)]
      exact ih (by omega)

theorem digit_drop (x n i : ℕ) :
    digit (x >>> (64 * n)) i = digit x (n+i) := by
  rw [digit,digit,Nat.shiftRight_eq_div_pow,pow_mul,← base_two,
    Nat.div_div_eq_div_mul,← pow_add]

private theorem digit_or (x y i : ℕ) :
    digit (x ||| y) i = digit x i ||| digit y i := by
  rw [digit,digit,digit,base_two,← pow_mul,Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem digit_keep (x i : ℕ) : digit x i &&& (base - 1) = digit x i := by
  have h := digit_lt x (i+1) i (by omega)
  rw [base_two] at h ⊢
  exact Nat.and_two_pow_sub_one_of_lt_two_pow h

private theorem gap (ha : 2 ≤ a) (hi : i < 2 ^ l) (hl : 2 ^ k ≤ j)
    (hj : j < a * 2 ^ k) : digit (gather a x k l) (a * 2 ^ k * i + j) = 0 := by
  cases k with
  | zero =>
    simp only [pow_zero] at hl hj ⊢
    rw [gather,digit_mask,digit_bands ha hi hj,ite_eq_right (by omega),Nat.and_zero]
  | succ k =>
    rw [gather,digit_mask,digit_bands ha hi hj,ite_eq_right (by omega),Nat.and_zero]

private theorem read_aux (ha : 2 ≤ a) (hi : i < 2 ^ l) (hj : j < 2 ^ k) :
    digit (gather a x k l) (a * 2 ^ k * i + j) = digit x (a * (2 ^ k * i + j)) := by
  induction k generalizing i j l with
  | zero =>
    rw [pow_zero] at hj
    rw [show j = 0 by omega,gather,pow_zero,digit_mask,
      digit_bands ha hi (by omega : 0 < a * 1),ite_eq_left (by decide),digit_keep]
    simp
  | succ k ih =>
    have hab : 2 ^ (k+1) ≤ a * 2 ^ k := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ ha
    have hsub : (a-1) * 2 ^ k + 2 ^ k = a * 2 ^ k := by
      rw [← Nat.succ_mul,show (a - 1).succ = a by omega]
    have he : a * 2 ^ (k+1) * i = a * 2 ^ k * (2*i) := by
      rw [pow_succ, ← mul_assoc, mul_assoc _ 2 i]
    have hi' : 2*i+1 < 2 ^ (l+1) := by rw [pow_succ']; omega
    have hl : j < a * 2 ^ (k+1) :=
      hj.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    rw [gather,digit_mask,digit_bands ha hi hl,ite_eq_left hj,digit_keep,
      digit_or,digit_drop,he]
    rw [pow_succ'] at hj hab
    rcases lt_or_ge j (2 ^ k) with h | h
    · rw [show (a-1) * 2 ^ k + (a * 2 ^ k * (2*i) + j) =
          a * 2 ^ k * (2*i) + ((a-1) * 2 ^ k + j) by omega,
        gap (j := (a-1) * 2 ^ k + j) ha (by omega : 2*i < 2 ^ (l+1))
          (by omega) (by omega),Nat.or_zero,
        ih (by omega : 2*i < 2 ^ (l+1)) h]
      rw [pow_succ, mul_assoc (2 ^ k) 2 i]
    · have he' : (a-1) * 2 ^ k + (a * 2 ^ k * (2*i) + j) =
          a * 2 ^ k * (2*i+1) + (j - 2 ^ k) := by rw [Nat.mul_add,mul_one]; omega
      rw [gap ha (by omega : 2*i < 2 ^ (l+1)) h (by omega),Nat.zero_or,he',
        ih hi' (by omega : j - 2 ^ k < 2 ^ k)]
      rw [Nat.mul_add (2 ^ k) (2*i) 1,mul_one,add_assoc,Nat.add_sub_of_le h]
      rw [pow_succ, mul_assoc (2 ^ k) 2 i]

theorem read (ha : 2 ≤ a) (hj : j < 2 ^ k) (x : ℕ) :
    digit (gather a x k 0) j = digit x (a * j) := by
  simpa only [mul_zero,zero_add] using read_aux (x := x) ha (by decide : 0 < 2 ^ 0) hj

end CollatzLocal.Narrow.Pack

/-!
# The array addressed by the packed row checker

The low index chooses a packet, and the remaining index chooses one
lane. A linear map of indices changes both the packet and the lane.
The offset of the lane includes the entire carry from the low index.
-/

namespace CollatzLocal.Narrow.Pack

open CollatzLocal.Batch

variable {n r k a b h o i j x y : ℕ} {p : ℕ → ℕ}

private theorem clean_lt (n x : ℕ) : clean n x < base ^ n := by
  refine (Nat.and_le_right ..).trans_lt ?_
  rw [copies]
  exact vec_lt (const_fits (by decide : 134217727 < base))

theorem clean_digit (hi : i < n) (x : ℕ) :
    digit (clean n x) i = digit x i &&& 134217727 := by
  rw [clean,digit_mask,copies,digit_vec (const_fits (by decide : 134217727 < base)) hi]

theorem clean_le (hi : i < n) (x : ℕ) : digit (clean n x) i ≤ 134217727 := by
  rw [clean_digit hi]
  exact Nat.and_le_right

private theorem clean_eq (hi : i < n) (hx : digit x i ≤ 134217727) :
    digit (clean n x) i = digit x i := by
  rw [clean_digit hi,show (134217727 : ℕ) = 2 ^ 27 - 1 by decide]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)

private theorem copies_lt (hx : x < base ^ n) (k : ℕ) :
    copiesOf n x k < base ^ (n * 2 ^ k) := by
  induction k with
  | zero => simpa [copiesOf] using hx
  | succ k ih =>
    rw [copiesOf,pow_succ,← mul_assoc,mul_two]
    exact join_lt ih ih

private theorem copies_digit (hx : x < base ^ n) (hi : i < 2 ^ k) (hj : j < n) :
    digit (copiesOf n x k) (n * i + j) = digit x j := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero] at hi
    rw [show i = 0 by omega,mul_zero,zero_add,copiesOf]
  | succ k ih =>
    rw [copiesOf]
    rcases lt_or_ge i (2 ^ k) with h | h
    · have hl := Nat.mul_le_mul_left n (show i+1 ≤ 2 ^ k from h)
      rw [Nat.mul_succ] at hl
      rw [digit_join_left (by omega)]
      exact ih h
    · rw [pow_succ,mul_two] at hi
      have he : n * i + j = n * 2 ^ k + (n * (i - 2 ^ k) + j) := by
        rw [← add_assoc,← mul_add,Nat.add_sub_of_le h]
      rw [he,digit_join_right (copies_lt hx k)]
      exact ih (by omega)

private theorem select_digit (hn : 6 ≤ n) (hk : n ≤ 2 ^ k)
    (ha : 2 ≤ a) (ha' : a ≤ 12) (ho : o < 23) (hj : j < n) (x : ℕ) :
    digit (select n k x a o) j = digit (clean n x) ((o + a * j) % n) := by
  have hp : 0 < n := by omega
  have hu := Nat.mul_le_mul ha' hj.le
  have hlim : (o + a * j) / n < 2 ^ 4 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  let t := copiesOf n (clean n x) 4
  have he : digit (gather a (t >>> (64 * o)) k 0) j =
      digit (clean n x) ((o + a * j) % n) := by
    rw [read ha (hj.trans_le hk),digit_drop]
    have hh := copies_digit (clean_lt n x) hlim (Nat.mod_lt (o + a * j) hp)
    rw [Nat.div_add_mod] at hh
    exact hh
  exact (clean_eq hj (he.trans_le (clean_le (Nat.mod_lt _ hp) x))).trans he

/-- Decoded periodic sequence, for any supplied packet function. -/
def value (n r : ℕ) (p : ℕ → ℕ) (z : ℕ) :=
  digit (clean n (p (z % r))) (z / r % n)

theorem value_le (hn : 0 < n) (r : ℕ) (p : ℕ → ℕ) (z : ℕ) :
    value n r p z ≤ 134217727 := clean_le (Nat.mod_lt _ hn) _

theorem value_mod (n r : ℕ) (p : ℕ → ℕ) (z : ℕ) :
    value n r p (z % (r * n)) = value n r p z := by
  rw [value, value, Nat.mod_mod_of_dvd z (dvd_mul_right r n),
    Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem read_pick (hn : 6 ≤ n) (hk : n ≤ 2 ^ k) (hh : h < r)
    (ha : 2 ≤ a) (ha' : a ≤ 12) (hb : b ≤ 10) (p : ℕ → ℕ) :
    pick n r k p h a b = vec n (fun j => value n r p (a * (h + r * j) + b)) := by
  have hl : 0 < r := by omega
  have hn' : (a * h + b) / r < 23 := by
    have hm := Nat.mul_le_mul ha' hh.le
    exact (Nat.div_lt_iff_lt_mul hl).mpr (by omega)
  refine digits_eq (clean_lt _ _) ?_
  intro j hj
  have he : a * (h + r * j) + b = a * h + b + r * (a * j) := by
    rw [mul_add, mul_left_comm a r, add_right_comm]
  dsimp only [pick]
  rw [select_digit hn hk ha ha' hn' hj,value,he,
    Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hl]

end CollatzLocal.Narrow.Pack

/-!
# Soundness of the simultaneous inequalities

No carry reaches the top bit of a 64-bit field. Adding all top bits
before subtracting prevents borrowing, and a remaining top bit in
every field proves every comparison in that packet.
-/

namespace CollatzLocal.Narrow.Pack

open CollatzLocal.Batch

variable {n r k h i j : ℕ} {p : ℕ → ℕ} {f g : ℕ → ℕ}

theorem compare_ok (hf : ∀ i < n, f i < high) (hg : ∀ i < n, g i < high)
    (h : compareAll n (vec n f) (vec n g) = true) : ∀ i < n, f i ≤ g i := by
  have hlo (i : ℕ) (hi : i < n) : f i ≤ g i + high := by
    have := hf i hi
    omega
  have hhi : Fits n (fun i => g i + high - f i) := by
    intro i hi
    have := hg i hi
    change g i + high - f i < base
    rw [twice]
    omega
  have hm : mask n = vec n (fun _ => high) := copies high n
  rw [compareAll, beq_iff_eq, hm, vec_sum, vec_diff hlo,
    vec_mask hhi (const_fits (by decide))] at h
  have hs := vec_inj (fun _ _ => (Nat.and_le_right ..).trans_lt (by decide : high < base))
    (const_fits (by decide : high < base)) h
  intro i hi
  have hv := hs i hi
  rw [top_bit (hhi i hi)] at hv
  change (if high ≤ g i + high - f i then high else 0) = high at hv
  have hp : 0 < high := by decide
  split at hv <;> omega

theorem row_ok (hn : 6 ≤ n) (hk : n ≤ 2 ^ k) (hh : h < r)
    (hrow : checkRow n r k p h = true) (hj : j < n) :
    Small.armRow (value n r p) (h + r * j) := by
  have hv (a b i : ℕ) := value_le (show 0 < n by omega) r p (a * (h + r * i) + b)
  have hd (a b : ℕ) (ha : 2 ≤ a) (ha' : a ≤ 12) (hb : b ≤ 10) :=
    read_pick hn hk hh ha ha' hb p
  simp only [checkRow, Bool.and_eq_true, and_assoc,
    hd 3 0 (by decide) (by decide) (by decide),
    hd 3 1 (by decide) (by decide) (by decide),
    hd 3 2 (by decide) (by decide) (by decide),
    hd 12 2 (by decide) (by decide) (by decide),
    hd 12 6 (by decide) (by decide) (by decide),
    hd 12 10 (by decide) (by decide) (by decide),
    hd 4 0 (by decide) (by decide) (by decide),
    hd 2 1 (by decide) (by decide) (by decide), vec_mul, vec_sum] at hrow
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hrow
  have l (b i : ℕ) (_hi : i < n) : 268435456 * value n r p (3 * (h + r * i) + b) < high := by
    have := hv 3 b i
    unfold high
    omega
  have z (b i : ℕ) (_hi : i < n) :
      220 * (77570243 * value n r p (12 * (h + r * i) + b)) < high := by
    have := hv 12 b i
    unfold high
    omega
  refine ⟨compare_ok (l 0) ?_ h₀ j hj, compare_ok (l 0) (z 2) h₁ j hj,
    compare_ok (l 1) ?_ h₂ j hj, compare_ok (l 2) ?_ h₃ j hj, compare_ok (l 2) (z 10) h₄ j hj⟩
  · intro i _
    have := hv 12 2 i
    have := hv 4 0 i
    unfold high
    omega
  · intro i _
    have := hv 12 6 i
    unfold high
    omega
  · intro i _
    have := hv 12 10 i
    have := hv 2 1 i
    unfold high
    omega

theorem checked_table (hn : 6 ≤ n) (hk : n ≤ 2 ^ k) (hr : 2 ≤ r)
    (htip : 134217727 ≤ 61 * digit (clean n (p 1)) 0)
    (hall : ∀ h < r, checkRow n r k p h = true) : Small.PrincipalTable := by
  have hnr : 0 < n := by omega
  have hrr : 0 < r := by omega
  have ht : 134217727 ≤ 61 * weightAt (r * n) (value n r p) 1 := by
    rw [weightAt,value_mod,value,Nat.mod_eq_of_lt (by omega : 1 < r),
      Nat.div_eq_of_lt (by omega : 1 < r),Nat.zero_mod]
    exact htip
  refine ⟨r * n,value n r p, Nat.mul_pos hrr hnr, by omega, ?_, ?_⟩
  · exact fun i _ => (value_le hnr r p i).trans ht
  intro i hi
  have hh := Nat.mod_lt i hrr
  have hj : i / r < n := (Nat.div_lt_iff_lt_mul hrr).mpr (by rwa [mul_comm])
  have hrow := row_ok hn hk hh (hall _ hh) hj
  rw [add_comm,Nat.div_add_mod] at hrow
  simpa only [Small.armRow,weightAt,value_mod] using hrow

def Span (f : ℕ → Bool) (s n : ℕ) : Prop := ∀ i < n, f (s + i) = true

theorem Span.of_block {f : ℕ → Bool} {s n : ℕ} (h : block f s n = true) : Span f s n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [block,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
    · exact ih h.2 i hl
    · exact h.1

theorem Span.append {f : ℕ → Bool} {s n m : ℕ}
    (a : Span f s n) (b : Span f (s + n) m) : Span f s (n + m) := by
  intro i hi
  rcases lt_or_ge i n with h | h
  · exact a i h
  · have hb := b (i - n) (by omega)
    rwa [add_assoc,Nat.add_sub_of_le h] at hb

theorem Span.all {f : ℕ → Bool} {r : ℕ} (h : Span f 0 r) : ∀ i < r, f i = true := by
  simpa only [Span,zero_add] using h

theorem Cover.span {f : ℕ → Bool} {s n : ℕ} (h : Cover f s n) : Span f s n := by
  induction h with
  | kernel h => exact Span.of_block h
  | append _ _ a b => exact a.append b

end CollatzLocal.Narrow.Pack
end
