module
public import FanJetHigh

/-! Ternary scatter. The checker inspects addresses and seven fixed masks
    only. The data argument of the scatter theorem is universally quantified. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Jet.High
open Batch

set_option maxHeartbeats 250000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1500000

def stripe (b : ℕ) := (bound 6561 - 1) / (bound (3*b)-1) * (bound b-1)
def expand (b x : ℕ) := (x ||| push (2*b) x ||| push (4*b) x) &&& stripe b
def spread (x : ℕ) := expand 1 (expand 3 (expand 9 (expand 27 (expand 81 (expand 243 (expand 729 x))))))
def braid (x y z : ℕ) := crop 6561 (spread x ||| push 1 (spread y) ||| push 2 (spread z))

def code (b i : ℕ) := if i%(3*b)<b then i/(3*b)*b + i%b + 1 else 0
def prev (b k i : ℕ) := if k≤i then code (3*b) (i-k) else 0
def readAt (f : ℕ → ℕ) (c : ℕ) := if c=0 then 0 else f (c-1)
def atLane (x i : ℕ) := crop 1 (advance i x)

def valid (b i : ℕ) : Prop :=
  let u := code b i
  let a := prev b 0 i
  let c := prev b (2*b) i
  let d := prev b (4*b) i
  (atLane (stripe b) i = if u=0 then 0 else base-1) ∧
    (u=0 ∨ (a=u ∧ c=0 ∧ d=0) ∨ (a=0 ∧ c=u ∧ d=0) ∨ (a=0 ∧ c=0 ∧ d=u))

instance (b i : ℕ) : Decidable (valid b i) := by unfold valid; infer_instance

def repeats (b : ℕ) : Prop :=
  crop (3*b) (stripe b) = bound b-1 ∧
  advance (3*b) (stripe b) = crop (6561-3*b) (stripe b)

instance (b : ℕ) : Decidable (repeats b) := by unfold repeats;infer_instance

private theorem in_crop {i n : ℕ} (x : ℕ) (hi : i<n) :
    atLane (crop n x) i = atLane x i := by
  rw [atLane,atLane,crop_eq,crop_eq,crop_eq,advance_eq,advance_eq,pow_one,
    ←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self x,←pow_succ,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow base hi)]

private theorem cycle_lanes (b : ℕ) (hb : 0<b) (h : repeats b) (i : ℕ) (hi : i<6561) :
    atLane (stripe b) i = atLane (bound b-1) (i%(3*b)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases lt_or_ge i (3*b) with hs|hs
    · rw [Nat.mod_eq_of_lt hs,←h.1,in_crop _ hs]
    have hc : atLane (stripe b) i = atLane (advance (3*b) (stripe b)) (i-3*b) := by
      rw [atLane,atLane,advance_eq,advance_eq,advance_eq,Nat.div_div_eq_div_mul,
        ←pow_add,Nat.add_sub_of_le hs]
    rw [hc,h.2,in_crop _ (by omega),ih _ (by omega) (by omega),Nat.mod_eq_sub_mod hs]

def simple (b i : ℕ) : Prop :=
  let u := code b i
  let a := prev b 0 i
  let c := prev b (2*b) i
  let d := prev b (4*b) i
  (atLane (bound b-1) (i%(3*b)) = if u=0 then 0 else base-1) ∧
    (u=0 ∨ (a=u ∧ c=0 ∧ d=0) ∨ (a=0 ∧ c=u ∧ d=0) ∨ (a=0 ∧ c=0 ∧ d=u))

instance (b i : ℕ) : Decidable (simple b i) := by unfold simple; infer_instance

private theorem build {b : ℕ} (hb : 0<b) (hr : repeats b)
    (i : Fin 6561) (h : simple b i) : valid b i := by
  unfold valid
  rw [cycle_lanes b hb hr i i.isLt]
  exact h

def full (b : ℕ) : Prop :=
  crop 1 (bound b-1)=base-1 ∧
  advance 1 (bound b-1)=crop (b-1) (bound b-1) ∧
  bound b-1 < base^b
instance (b : ℕ) : Decidable (full b) := by unfold full;infer_instance

private theorem lane (b j : ℕ) (h : full b) :
    atLane (bound b-1) j = if j<b then base-1 else 0 := by
  induction j with
  | zero =>
    have hb : 0<b := by
      by_contra! hh
      obtain rfl : b=0 := by omega
      have := h.1
      exact (by decide +kernel : crop 1 (bound 0-1)≠base-1) this
    simpa only [atLane,advance_eq,pow_zero,Nat.div_one,ite_eq_left hb] using h.1
  | succ j ih =>
    by_cases hb : j+1<b
    · have hc : atLane (bound b-1) (j+1) = atLane (advance 1 (bound b-1)) j := by
        rw [atLane,atLane,advance_eq,advance_eq,advance_eq,Nat.div_div_eq_div_mul,
          ←pow_add,Nat.add_comm 1]
      rw [hc,h.2.1,in_crop _ (by omega),ih,ite_eq_left hb,ite_eq_left (by omega : j<b)]
    · have hl := h.2.2.trans_le (Nat.pow_le_pow_right base_pos (le_of_not_gt hb))
      rw [ite_eq_right hb,atLane,advance_eq,Nat.div_eq_of_lt hl,crop_eq,Nat.zero_mod]

private theorem simple_of {b : ℕ} (hf : full b)
    (i : Fin 6561)
    (h : code b i = 0 ∨
      (prev b 0 i = code b i ∧ prev b (2*b) i=0 ∧ prev b (4*b) i=0) ∨
      (prev b 0 i=0 ∧ prev b (2*b) i=code b i ∧ prev b (4*b) i=0) ∨
      (prev b 0 i=0 ∧ prev b (2*b) i=0 ∧ prev b (4*b) i=code b i)) : simple b i := by
  refine ⟨?_, h⟩
  rw [lane b _ hf]
  unfold code
  split <;> simp

private theorem small1 : ∀ i : Fin 6561, simple 1 i := by
  intro i
  refine simple_of (by decide +kernel) i ?_
  simp only [prev,code]
  split_ifs <;> omega
private theorem small3 : ∀ i : Fin 6561, simple 3 i := by
  intro i
  refine simple_of (by decide +kernel) i ?_
  simp only [prev,code]
  split_ifs <;> omega
private theorem small9 : ∀ i : Fin 6561, simple 9 i := by
  intro i
  refine simple_of (by decide +kernel) i ?_
  simp only [prev,code]
  split_ifs <;> omega
private theorem small27 : ∀ i : Fin 6561, simple 27 i := by
  intro i
  refine simple_of (by decide +kernel) i ?_
  simp only [prev,code]
  split_ifs <;> omega
private theorem small81 : ∀ i : Fin 6561, simple 81 i := by
  intro i
  refine simple_of (by decide +kernel) i ?_
  simp only [prev,code]
  split_ifs <;> omega
private theorem small243 : ∀ i : Fin 6561, simple 243 i := by
  intro i
  refine simple_of (by decide +kernel) i ?_
  simp only [prev,code]
  split_ifs <;> omega
private theorem small729 : ∀ i : Fin 6561, simple 729 i := by
  intro i
  refine simple_of (by decide +kernel) i ?_
  simp only [prev,code]
  split_ifs <;> omega

theorem masks : ∀ i : Fin 6561, valid 1 i ∧ valid 3 i ∧ valid 9 i ∧
    valid 27 i ∧ valid 81 i ∧ valid 243 i ∧ valid 729 i := by
  intro i
  exact ⟨build (by decide) (by decide +kernel) i (small1 i),
    build (by decide) (by decide +kernel) i (small3 i),
    build (by decide) (by decide +kernel) i (small9 i),
    build (by decide) (by decide +kernel) i (small27 i),
    build (by decide) (by decide +kernel) i (small81 i),
    build (by decide) (by decide +kernel) i (small243 i),
    build (by decide) (by decide +kernel) i (small729 i)⟩

theorem digit_or (x y i : ℕ) : digit (x ||| y) i = digit x i ||| digit y i := by
  rw [digit,digit,digit,base_two,← pow_mul,Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem digit_push (x k i : ℕ) :
    digit (push k x) i = if k ≤ i then digit x (i-k) else 0 := by
  rw [push_eq,digit]
  split
  · rename_i h
    have hi : base^i = base^k * base^(i-k) := by rw [← pow_add,Nat.add_sub_of_le h]
    rw [hi,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (pow_pos base_pos _)]
    rfl
  · rename_i h
    have hk : base^k = base^i * (base * base^(k-i-1)) := by
      rw [← pow_succ',←pow_add,show i+(k-i-1+1)=k by omega]
    rw [hk,mul_assoc,mul_assoc,Nat.mul_div_cancel_left _ (pow_pos base_pos _),Nat.mul_mod_right]

theorem digit_expand {b i x : ℕ} {f : ℕ → ℕ} (hi : i<6561) (hv : valid b i)
    (h : ∀ j<6561, digit x j = readAt f (code (3*b) j)) :
    digit (expand b x) i = readAt f (code b i) := by
  have hp (k : ℕ) : digit (push k x) i = readAt f (prev b k i) := by
    rw [digit_push,prev]
    split
    · exact h _ (by omega)
    · rfl
  have hz : digit x i = readAt f (prev b 0 i) := by simpa [prev] using h i hi
  have hd : digit (stripe b) i = atLane (stripe b) i := by
    rw [atLane,crop_eq,advance_eq,pow_one,digit]
  obtain ⟨hm,hw⟩ := hv
  rw [expand,digit_mask,hd,hm]
  by_cases hu : code b i = 0
  · rw [ite_eq_left hu,Nat.and_zero,hu]; rfl
  rw [ite_eq_right hu,base_two,Nat.and_two_pow_sub_one_eq_mod,←base_two,
    Nat.mod_eq_of_lt (digit_lt _ 6561 i hi),digit_or,digit_or,hp,hp,hz]
  rcases hw with he | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · exact (hu he).elim
  all_goals rw [ha,hb,hc]; simp [readAt]

theorem spread_digit {f : ℕ → ℕ} (hf : Fits 2187 f) (i : ℕ) (hi : i<6561) :
    digit (spread (vec 2187 f)) i = if i%3=0 then f (i/3) else 0 := by
  have h0 (j : ℕ) (hj : j<6561) : digit (vec 2187 f) j = readAt f (code 2187 j) := by
    by_cases hk : j < 2187
    · rw [digit_vec hf hk,code,show 3*2187=6561 by decide,Nat.mod_eq_of_lt hj,
        Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hk,ite_eq_left hk]
      simp [readAt]
    · have hl := Nat.pow_le_pow_right base_pos (show 2187≤j by omega)
      rw [code,show 3*2187=6561 by decide,Nat.mod_eq_of_lt hj,ite_eq_right hk,
        digit,Nat.div_eq_of_lt ((vec_lt hf).trans_le hl)]
      simp [readAt]
  have h1 := fun j hj => digit_expand hj (masks ⟨j,hj⟩).2.2.2.2.2.2 h0
  have h2 := fun j hj => digit_expand hj (masks ⟨j,hj⟩).2.2.2.2.2.1 h1
  have h3 := fun j hj => digit_expand hj (masks ⟨j,hj⟩).2.2.2.2.1 h2
  have h4 := fun j hj => digit_expand hj (masks ⟨j,hj⟩).2.2.2.1 h3
  have h5 := fun j hj => digit_expand hj (masks ⟨j,hj⟩).2.2.1 h4
  have h6 := fun j hj => digit_expand hj (masks ⟨j,hj⟩).2.1 h5
  have h7 := digit_expand hi (masks ⟨i,hi⟩).1 h6
  rw [spread,h7]
  by_cases h : i%3=0
  · simp [code,readAt,h,Nat.mod_one]
  · have hk : ¬i%3<1 := by omega
    simp [code,readAt,h,hk]

theorem crop_digits (n x : ℕ) : crop n x = vec n (digit x) := by
  rw [crop_eq]
  refine digits_eq (Nat.mod_lt _ (pow_pos base_pos _)) fun i hi => ?_
  rw [digit,digit,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self x,
    ←pow_succ, Nat.mod_mod_of_dvd _ (pow_dvd_pow base hi)]

def braided (f g h : ℕ → ℕ) (i : ℕ) :=
  if i%3 = 0 then f (i/3) else if i%3 = 1 then g (i/3) else h (i/3)

theorem braid_eq {f g h : ℕ → ℕ}
    (hf : Fits 2187 f) (hg : Fits 2187 g) (hh : Fits 2187 h) :
    braid (vec 2187 f) (vec 2187 g) (vec 2187 h) = vec 6561 (braided f g h) := by
  rw [braid,crop_digits]
  refine vec_congr fun i hi => ?_
  rw [digit_or,digit_or,digit_push,digit_push,spread_digit hf i hi,
    spread_digit hg _ (by omega),spread_digit hh _ (by omega),braided]
  rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with hu|hu|hu
  · rw [ite_eq_left hu,ite_eq_left hu]
    by_cases hi0 : i=0
    · simp [hi0]
    · simp [show (i-1)%3≠0 by omega,show (i-2)%3≠0 by omega]
  · simp [hu,show 1≤i by omega,show (i-1)%3=0 by omega,show (i-1)/3=i/3 by omega]
    split
    · simp [show (i-2)%3≠0 by omega]
    · simp
  · simp [hu,show 1≤i by omega,show 2≤i by omega,show (i-1)%3≠0 by omega,
      show (i-2)%3=0 by omega,show (i-2)/3=i/3 by omega]

#print axioms braid_eq
#print axioms masks
#print axioms digit_expand
end CollatzLocal.TritCube.Path.Fan.Jet.High
end
