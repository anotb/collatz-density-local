module

public import Level.Count.Comparison.CompactFields
public import Level.Count.Header.HeaderCheck

/-!
# Certified fixed-class packets

The checker compares packed values with a consecutive arithmetic
progression and a bounded multiple of the modulus.  Both sides fit
in the fields, so integer equality checks every digit separately.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Compact.Lane
open CollatzLocal.Batch
open CollatzLocal.Fold

variable {D r k s n m z i q : ℕ}

private theorem ramp_vec (n : ℕ) : ramp n = vec n id := by
  have he : (base - 1) * vec n id + base * vec n (fun _ => 1) = n * base ^ n := by
    induction n with
    | zero => simp [vec]
    | succ n ih =>
      rw [vec_last, vec_last, pow_succ]
      simp only [id_eq, mul_one]
      calc
        _ = ((base - 1) * vec n id + base * vec n (fun _ => 1)) +
          ((base - 1) * (base ^ n * n) + base * base ^ n) := by ring
        _ = _ := by rw [ih]; unfold base; ring
  rw [ramp, bound_pow, ones, ← he, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

private theorem target_vec (n k s : ℕ) :
    targets n k s = vec n (fun i => 1 + 3 ^ k * (s + i)) := by
  rw [targets, copies, ramp_vec, ones, vec_sum, vec_mul, vec_sum]
  simp only [id_eq]

private def total (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => scaled q x 4 + 3 * total q xs

private theorem total_bound (hq : 0 < q) (xs : List ℕ) :
    2 * total q xs + q * 32768 ≤ 3 ^ xs.length * (q * 32768) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hb := scaled_small hq x (show 4 ≤ 4 by decide)
    rw [total, List.length_cons, pow_succ', mul_assoc]
    omega

private theorem total_value (q : ℕ) (xs : List ℕ) :
    total q xs ≡ Header.value xs [MOD q] := by
  induction xs with
  | nil => exact Nat.ModEq.rfl
  | cons x xs ih =>
    rw [total, Header.value]
    refine Nat.ModEq.add ?_ (ih.mul_left _)
    unfold scaled
    refine ((Nat.mod_modEq _ _).mul_right _).trans ?_
    rw [← pow_add, show (2 : ℕ) ^ 4 = 16 by decide, Nat.div_add_mod]

private def row (xs : List ℕ) (i : ℕ) : List ℕ := xs.map (fun x => digit x i)

private theorem fields {f : ℕ → ℕ} {xs : List ℕ}
    (hq : 0 < q) (hq' : q * 32768 < base) (hm : 16 * m ≤ high)
    (hf : Clean n f) (ht : ∀ i < n, f i ≤ 16 * m) (hv : valid n (vec n f) xs = true) :
    (∀ i < n, Header.valid (f i) (row xs i) = true) ∧
      value n q m xs = vec n (fun i => total q (row xs i)) := by
  induction xs generalizing f with
  | nil => simp [row, value, Header.valid, total, vec_zero]
  | cons x xs ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hx, hz⟩, hc⟩, hu⟩ := hv
    rw [bound_pow] at hx
    have he := vec_digit hx
    rw [← he] at hz hc hu
    have hg := clean_of (digit_lt x n) hz
    have hs := ordered_pairs hg hf hc
    have hl (i : ℕ) (hi : i < n) := (hs i hi).trans_le (ht i hi)
    obtain ⟨hvalid, hval⟩ := ih hg (fun i hi => (hl i hi).le) hu
    constructor
    · intro i hi
      change Header.valid (f i) (digit x i :: row xs i) = true
      rw [Header.valid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hs i hi, hvalid i hi⟩
    · rw [value, hval]
      have hp := expand_vec hg hm hl hq hq' (by decide : 4 ≤ 4)
      rw [he] at hp
      rw [hp, vec_mul, vec_sum]
      rfl

private theorem unpack_length (n w r z : ℕ) : (unpack n w r z).length = r := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih => rw [unpack, List.length_cons, ih]

private theorem target_small (hk : 0 < k) (hs : s + n ≤ 3 ^ 13) (hi : i < n) :
    1 + 3 ^ k * (s + i) < 3 ^ (k + 13) := by
  have hp : 1 < (3 : ℕ) ^ k := one_lt_pow₀ (by decide) hk.ne'
  have hd := Nat.mul_le_mul_left (3 ^ k) (show s + i + 1 ≤ 3 ^ 13 by omega)
  rw [pow_add]
  rw [Nat.mul_succ] at hd
  omega

private theorem compare {f g : ℕ → ℕ} {b X : ℕ}
    (hq : 0 < q) (hb : q * (b + 1) < base)
    (hf : Fits n f) (hg : ∀ i < n, g i < q)
    (he : vec n f = vec n g + q * (X &&& (b * repeatOnes n))) :
    ∀ i < n, f i ≡ g i [MOD q] := by
  have hl : b < base := by
    have ht := Nat.le_mul_of_pos_left (b + 1) hq
    omega
  let c := X &&& (b * repeatOnes n)
  have hc : c < base ^ n := by
    unfold c
    rw [copies]
    exact (Nat.and_le_right ..).trans_lt (vec_lt (const_fits hl))
  have hd (i : ℕ) (hi : i < n) : digit c i ≤ b := by
    rw [show c = X &&& (b * repeatOnes n) from rfl, digit_mask, copies,
      digit_vec (const_fits hl) hi]
    exact Nat.and_le_right
  have hh : Fits n (fun i => g i + q * digit c i) := by
    intro i hi
    have h₁ := hg i hi
    have h₂ := Nat.mul_le_mul_left q (hd i hi)
    rw [Nat.mul_succ] at hb
    change g i + q * digit c i < base
    omega
  change vec n f = vec n g + q * c at he
  rw [← vec_digit hc, vec_mul, vec_sum] at he
  intro i hi
  rw [vec_inj hf hh he i hi, add_comm]
  exact Nat.ModEq.modulus_mul_add

private theorem retop {d : ℕ} {xs : List ℕ}
    (hv : Header.valid D (row xs i) = true)
    (hd : d = D ∨ digit (xs.headD 0) i < d) :
    Header.valid d (row xs i) = true := by
  rcases hd with rfl | hd
  · exact hv
  cases xs with
  | nil => rfl
  | cons x xs =>
    change digit x i < d at hd
    change Header.valid D (digit x i :: row xs i) = true at hv
    change Header.valid d (digit x i :: row xs i) = true
    rw [Header.valid, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    exact ⟨hd, hv.2⟩

theorem packet_trim {d : ℕ} (hc : check D r k s n z = true) (hi : i < n)
    (hd : d = D ∨ digit ((unpack n (64 / r) r z).headD 0) i < d) :
    Header.Realizes d r (k + 13) (1 + 3 ^ k * (s + i)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hD, hk, _, hs, hb, hq⟩, hv⟩, he⟩ := hc
  let q := 3 ^ (k + 13)
  let m := (D + 15) / 16
  let xs := unpack n (64 / r) r z
  have hpos : 0 < q := by unfold q; positivity
  have hlim : q * 32768 < base :=
    (Nat.le_mul_of_pos_left _ (show 0 < 3 ^ r by positivity)).trans_lt hb
  have hhigh : D < high := hD.trans_lt (by decide)
  have hm : 16 * m ≤ high := by unfold m high; omega
  have htop : Clean n (fun _ => D) := fun _ _ => hhigh
  rw [copies] at hv
  obtain ⟨hvalid, hvalue⟩ := fields hpos hlim hm htop
    (fun _ _ => by unfold m; omega) hv
  have hlen (j : ℕ) : (row xs j).length = r := by simp [row, xs, unpack_length]
  have hf : Fits n (fun j => total q (row xs j)) := by
    intro j _
    have h := total_bound hpos (row xs j)
    rw [hlen] at h
    exact (show total q (row xs j) ≤ 3 ^ r * (q * 32768) by omega).trans_lt hb
  rw [hvalue, target_vec] at he
  have heq := compare hpos hq hf (fun _ hj => target_small hk hs hj) he i hi
  have hw := Header.realize_list (row xs i) (retop (hvalid i hi) hd) (k+13)
  rw [hlen] at hw
  exact hw.congr ((total_value q (row xs i)).symm.trans heq)

theorem Cover.sound (h : Cover D r k s n) (hi : i < n) :
    Header.Realizes D r (k + 13) (1 + 3 ^ k * (s + i)) := by
  induction h generalizing i with
  | packet z h => exact packet_trim h hi (Or.inl rfl)
  | @join s n m _ _ ih jh =>
    by_cases hb : i < n
    · exact ih hb
    rw [show s + i = s + n + (i - n) by omega]
    exact jh (by omega)

theorem Cover.writes (h : Cover D r k 0 (3 ^ 13)) : Header.Writes D r k 13 1 := by
  intro i hi
  simpa only [zero_add] using h.sound hi

end CollatzLocal.Narrow.Compact.Lane
end
