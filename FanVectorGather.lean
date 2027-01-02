module
public import FanVector

/-! Ternary scatter. The checker inspects addresses and five fixed masks
    only. The data argument of the scatter theorem is universally quantified. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Vector
open Batch

set_option maxHeartbeats 25000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 150000

def stripe (b : ℕ) := (bound 729 - 1) / (bound (3*b)-1) * (bound b-1)
def expand (b x : ℕ) := (x ||| push (2*b) x ||| push (4*b) x) &&& stripe b
def spread (x : ℕ) := expand 1 (expand 3 (expand 9 (expand 27 (expand 81 x))))
def braid (x y z : ℕ) := crop 729 (spread x ||| push 1 (spread y) ||| push 2 (spread z))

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

theorem masks : ∀ i : Fin 729, valid 1 i ∧ valid 3 i ∧ valid 9 i ∧
    valid 27 i ∧ valid 81 i := by decide +kernel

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

theorem digit_expand {b i x : ℕ} {f : ℕ → ℕ} (hi : i<729) (hv : valid b i)
    (h : ∀ j<729, digit x j = readAt f (code (3*b) j)) :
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
    Nat.mod_eq_of_lt (digit_lt _ 729 i hi),digit_or,digit_or,hp,hp,hz]
  rcases hw with he | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · exact (hu he).elim
  all_goals rw [ha,hb,hc]; simp [readAt]

theorem spread_digit {f : ℕ → ℕ} (hf : Fits 243 f) (i : ℕ) (hi : i<729) :
    digit (spread (vec 243 f)) i = if i%3=0 then f (i/3) else 0 := by
  have h0 (j : ℕ) (hj : j<729) : digit (vec 243 f) j = readAt f (code 243 j) := by
    by_cases hk : j < 243
    · rw [digit_vec hf hk,code,show 3*243=729 by decide,Nat.mod_eq_of_lt hj,
        Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hk,ite_eq_left hk]
      simp [readAt]
    · have hl := Nat.pow_le_pow_right base_pos (show 243≤j by omega)
      rw [code,show 3*243=729 by decide,Nat.mod_eq_of_lt hj,ite_eq_right hk,
        digit,Nat.div_eq_of_lt ((vec_lt hf).trans_le hl)]
      simp [readAt]
  have h1 := fun j hj => digit_expand hj (masks ⟨j,hj⟩).2.2.2.2 h0
  have h2 := fun j hj => digit_expand hj (masks ⟨j,hj⟩).2.2.2.1 h1
  have h3 := fun j hj => digit_expand hj (masks ⟨j,hj⟩).2.2.1 h2
  have h4 := fun j hj => digit_expand hj (masks ⟨j,hj⟩).2.1 h3
  have h5 := digit_expand hi (masks ⟨i,hi⟩).1 h4
  rw [spread,h5]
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
    (hf : Fits 243 f) (hg : Fits 243 g) (hh : Fits 243 h) :
    braid (vec 243 f) (vec 243 g) (vec 243 h) = vec 729 (braided f g h) := by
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
end CollatzLocal.TritCube.Path.Fan.Vector
end
