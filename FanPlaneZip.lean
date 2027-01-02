module
public import FanVectorStep

/-! Bit interleaving the two parts at lane 365 realizes j ↦ 365 j modulo 729. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Plane
open Batch _root_.CollatzLocal.TritCube.Path.Fan.Vector
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 150000

def bar (b : ℕ) := (bound 1024 - 1) / (bound (2*b) - 1) * (bound b - 1)
def grow (b x : ℕ) := (x ||| push b x) &&& bar b
def evenLanes (x : ℕ) := grow 1 (grow 2 (grow 4 (grow 8 (grow 16
   (grow 32 (grow 64 (grow 128 (grow 256 (crop 512 x)))))))))
def zip (x : ℕ) := crop 729 (evenLanes x ||| push 1 (evenLanes (advance 365 x)))

def key (b i : ℕ) := if i%(2*b)<b then i/(2*b)*b + i%b + 1 else 0
def before (b i : ℕ) := if b≤i then key (2*b) (i-b) else 0
def right (b i : ℕ) : Prop :=
  let u := key b i
  let a := key (2*b) i
  let c := before b i
  (atLane (bar b) i = if u=0 then 0 else base-1) ∧
    (u=0 ∨ (a=u ∧ c=0) ∨ (a=0 ∧ c=u))

instance (b i : ℕ) : Decidable (right b i) := by unfold right; infer_instance

theorem bars : ∀ i : Fin 729, right 1 i ∧ right 2 i ∧ right 4 i ∧ right 8 i ∧
    right 16 i ∧ right 32 i ∧ right 64 i ∧ right 128 i ∧ right 256 i := by decide +kernel

theorem digit_grow {b i x : ℕ} {f : ℕ → ℕ} (hi : i<729) (hv : right b i)
    (h : ∀ j<729, digit x j = readAt f (key (2*b) j)) :
    digit (grow b x) i = readAt f (key b i) := by
  have hp : digit (push b x) i = readAt f (before b i) := by
    rw [digit_push,before]
    split
    · exact h _ (by omega)
    · rfl
  have hd : digit (bar b) i = atLane (bar b) i := by
    rw [atLane,crop_eq,advance_eq,pow_one,digit]
  obtain ⟨hm,hw⟩ := hv
  rw [grow,digit_mask,hd,hm]
  by_cases hu : key b i = 0
  · rw [ite_eq_left hu,Nat.and_zero,hu]; rfl
  rw [ite_eq_right hu,base_two,Nat.and_two_pow_sub_one_eq_mod,←base_two,
    Nat.mod_eq_of_lt (digit_lt _ 729 i hi),digit_or,hp,h i hi]
  rcases hw with he | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact (hu he).elim
  all_goals rw [ha,hb]; simp [readAt]

theorem digit_even (x i : ℕ) (hi : i<729) :
    digit (evenLanes x) i = if i%2=0 then digit x (i/2) else 0 := by
  have h0 (j : ℕ) (hj : j<729) : digit (crop 512 x) j = readAt (digit x) (key 512 j) := by
    have hj' : j < 1024 := by omega
    have hf : Fits 512 (digit x) := fun k hk => digit_lt _ _ k hk
    rw [crop_digits,key,show 2*512=1024 by decide,Nat.mod_eq_of_lt hj',Nat.div_eq_of_lt hj']
    by_cases hk : j < 512
    · rw [digit_vec hf hk,Nat.mod_eq_of_lt hk,ite_eq_left hk]
      simp [readAt]
    · have hl := Nat.pow_le_pow_right base_pos (show 512≤j by omega)
      rw [ite_eq_right hk,digit,Nat.div_eq_of_lt ((vec_lt hf).trans_le hl)]
      simp [readAt]
  have h1 := fun j hj => digit_grow hj (bars ⟨j,hj⟩).2.2.2.2.2.2.2.2 h0
  have h2 := fun j hj => digit_grow hj (bars ⟨j,hj⟩).2.2.2.2.2.2.2.1 h1
  have h3 := fun j hj => digit_grow hj (bars ⟨j,hj⟩).2.2.2.2.2.2.1 h2
  have h4 := fun j hj => digit_grow hj (bars ⟨j,hj⟩).2.2.2.2.2.1 h3
  have h5 := fun j hj => digit_grow hj (bars ⟨j,hj⟩).2.2.2.2.1 h4
  have h6 := fun j hj => digit_grow hj (bars ⟨j,hj⟩).2.2.2.1 h5
  have h7 := fun j hj => digit_grow hj (bars ⟨j,hj⟩).2.2.1 h6
  have h8 := fun j hj => digit_grow hj (bars ⟨j,hj⟩).2.1 h7
  have h9 := digit_grow hi (bars ⟨i,hi⟩).1 h8
  rw [evenLanes,h9]
  by_cases h : i%2=0
  · simp [key,readAt,h,Nat.mod_one]
  · have hk : ¬i%2<1 := by omega
    simp [key,readAt,h,hk]

theorem zip_eq (x : ℕ) : zip x = layout 1 (digit x) := by
  rw [zip,crop_digits,layout]
  refine vec_congr fun i hi => ?_
  rw [digit_or,digit_push,digit_even x i hi,show stride 1 = 365 by decide]
  by_cases h : i%2=0
  · rw [ite_eq_left h,show (365*i)%729=i/2 by omega]
    by_cases hz : i=0
    · simp [hz]
    · simp [show 1≤i by omega,digit_even _ _ (show i-1<729 by omega),show (i-1)%2≠0 by omega]
  · rw [ite_eq_right h,ite_eq_left (show 1≤i by omega),
      digit_even _ _ (by omega),ite_eq_left (show (i-1)%2=0 by omega),Nat.zero_or,
      show (365*i)%729=365+(i-1)/2 by omega,digit,advance_eq,digit,
      Nat.div_div_eq_div_mul,←pow_add]

#print axioms zip_eq
end CollatzLocal.TritCube.Path.Fan.Plane
end
