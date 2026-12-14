module

public import Level.Count.Arc.ArcRows

/-!
# Sliding windows of count columns

On every step a window either stays fixed or moves one position.
In the first case the highest column has one discarded child. In
the second the discarded child is at the low end. Other children
outside the chosen window have zero parents.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger
open Five.Baby (origin Point)

def lo (t : ℕ) := (t+1-64)/2

def inside (t j : ℕ) : Bool := decide (lo (t+1) ≤ j ∧ j < lo (t+1)+64)

def count (t : ℕ) : ℕ := min 64 (t+1-lo t)

def lost (t : ℕ) : ℕ := if lo t = lo (t+1) then lo t+64 else lo t

theorem lo_zero : lo 0 = 0 := by decide

theorem lo_step (t : ℕ) : lo (t+1) = lo t ∨ lo (t+1) = lo t+1 := by
  unfold lo
  omega

theorem lo_le (t : ℕ) : lo t ≤ t := by
  unfold lo
  omega

theorem count_le (t : ℕ) : count t ≤ 64 := min_le_left _ _

theorem count_end (t : ℕ) : lo t + count t ≤ t+1 := by
  have h := lo_le t
  unfold count
  omega

variable {Z : Row} {t j i n : ℕ}

abbrev A (Z : Row) := states Z inside

theorem outside (h : j < lo t ∨ lo t+64 ≤ j ∨ t < j) :
    A Z t j = origin := by
  unfold A
  cases t with
  | zero =>
    rw [lo_zero] at h
    rw [states, if_neg (by omega)]
  | succ t =>
    rw [states_step, if_neg]
    simp only [inside,decide_eq_true_eq]
    omega

theorem left_eq (Z : Row) (t j : ℕ) : left (A Z) t j = A Z t j := by
  rw [left]
  split
  · rfl
  exact (outside (Or.inr (Or.inr (by omega)))).symm

theorem right_eq_zero (Z : Row) (t : ℕ) : right (A Z) t (lo t) = origin := by
  rw [right]
  split
  · rfl
  exact outside (Or.inl (by omega))

theorem right_eq_succ (Z : Row) (t j : ℕ) : right (A Z) t (j+1) = A Z t j := by
  simp only [right,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]

theorem kept (t : ℕ) (hi : i < 64) : inside t (lo (t+1)+i) = true := by
  simp only [inside,decide_eq_true_eq]
  omega

theorem lost_out (t : ℕ) : inside t (lost t) = false := by
  rcases lo_step t with he|he
  · rw [lost,if_pos he.symm]
    simp [inside,he]
  rw [lost,if_neg (by omega)]
  simp [inside,he]

theorem lost_pair (Z : Row) (t : ℕ) :
    (left (A Z) t (lost t)).b + (right (A Z) t (lost t)).b =
      (A Z t (if lo t = lo (t+1) then lo t+63 else lo t)).b := by
  rw [left_eq,lost]
  split
  · rw [show lo t+64 = (lo t+63)+1 by omega,right_eq_succ,
      outside (show lo t+63+1 < lo t ∨ lo t+64 ≤ lo t+63+1 ∨ t < lo t+63+1 by omega)]
    exact Nat.zero_add _
  rw [right_eq_zero]
  exact Nat.add_zero _

theorem cost_lost (Z : Row) (l t : ℕ) :
    pay l (A Z) inside t (lost t) =
      ((A Z t (if lo t = lo (t+1) then lo t+63 else lo t)).b + 1) / 2 := by
  simp only [pay,charge,lost_out,Bool.false_eq_true,↓reduceIte,removedCharge,lost_pair]

theorem no_cost {t j : ℕ} (Z : Row) (l : ℕ) (ho : inside t j = false) (hn : j ≠ lost t) :
    pay l (A Z) inside t j = 0 := by
  have hh : j < lo t ∨ lo t+64 < j := by
    have hs := lo_step t
    simp only [inside,decide_eq_false_iff_not] at ho
    unfold lost at hn
    split at hn <;> omega
  have hl : left (A Z) t j = origin := (left_eq _ _ _).trans (outside (by omega))
  have hr : right (A Z) t j = origin := by
    rw [right]
    split
    · rfl
    exact outside (by omega)
  rw [pay,hl,hr,charge,ho]
  rfl

theorem slot_step (Z : Row) (t : ℕ) (hi : i < 64) :
    let j := lo (t+1)+i
    xy (A Z (t+1) j) = Column.child (xy (left (A Z) t j)) (xy (right (A Z) t j))
      (xy (Z t (j-1))) := by
  intro j
  by_cases hj : j ≤ t+1
  · have he := states_formed Z inside hj
    rw [Formed, if_pos (kept t hi)] at he
    exact he
  have hl : left (A Z) t j = origin := by rw [left, if_neg (by omega)]
  have hr : right (A Z) t j = origin := by
    rw [right, if_neg (by omega)]
    exact outside (by omega)
  rw [hl,hr,outside (show j < lo (t+1) ∨ lo (t+1)+64 ≤ j ∨ t+1 < j by omega)]
  simp [Column.child,Column.multiply,Column.roundedComponent,xy,origin]

theorem slot_radius (Z : Row) (t : ℕ) (hi : i < count (t+1)) :
    (A Z (t+1) (lo (t+1)+i)).b =
      Column.length (xy (A Z (t+1) (lo (t+1)+i))) := by
  have he := count_end (t+1)
  have hj : lo (t+1)+i ≤ t+1 := by omega
  unfold A
  rw [states_step,if_pos ⟨hj,kept t (hi.trans_le (count_le _))⟩]
  rfl

theorem slot_zero (Z : Row) (t : ℕ) (hi : count t ≤ i) :
    A Z t (lo t+i) = origin := by
  apply outside
  unfold count at hi
  omega

theorem cost_active (Z : Row) (l t : ℕ) (hi : i < 64) :
    let j := lo (t+1)+i
    pay l (A Z) inside t j = activeCharge (right (A Z) t j).b (variationUnits l t (j-1)) := by
  simp only [pay,charge,kept t hi,↓reduceIte]

end CollatzLocal.Narrow.Trace
end

/-!
# Shifting the two parent vectors

Coordinates are stored with bias 2^51 and the radial component has
bias zero. The same shift formulas apply to all three projections.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger Diagonal Column
open Five.Baby (origin Point)

def view (Z : Row) (t : ℕ) (f : Point → ℕ) : ℕ :=
  vec B 64 (fun i => f (A Z t (lo t+i)))

def pushLeft (t fill x : ℕ) : ℕ :=
  if lo t = lo (t+1) then x else x/B + B^63*fill

def pushRight (t fill x : ℕ) : ℕ :=
  if lo t = lo (t+1) then fill + B*(x % B^63) else x

def dropEdge (t x : ℕ) : ℕ :=
  if lo t = lo (t+1) then x/B^63 % B else x % B

variable {Z : Row} {t n j : ℕ} {f : Point → ℕ}

def FitsRow (Z : Row) (t : ℕ) (f : Point → ℕ) : Prop :=
  Radix B 64 (fun i => f (A Z t (lo t+i)))

theorem tail_eq {v : ℕ → ℕ} (h : v 0 < B) :
    vec B 64 v / B = vec B 63 (fun i => v (i+1)) := by
  rw [vec_head B 63, Nat.add_mul_div_left _ _ (by decide : 0 < B), Nat.div_eq_of_lt h,
    Nat.zero_add]

theorem pushLeft_eq (h : FitsRow Z t f) :
    pushLeft t (f origin) (view Z t f) =
      vec B 64 (fun i => f (left (A Z) t (lo (t+1)+i))) := by
  rw [pushLeft,view]
  split
  · next he =>
      simp only [← he,left_eq]
  next he =>
    have hs : lo (t+1) = lo t+1 := (lo_step t).resolve_left (Ne.symm he)
    rw [tail_eq (h 0 (by decide)), vec_tail B 63, hs]
    refine congrArg₂ Nat.add ?_ ?_
    · exact vec_congr fun i _ => by rw [left_eq,show lo t+(i+1) = lo t+1+i by omega]
    rw [left_eq,outside (show lo t+1+63 < lo t ∨ lo t+64 ≤ lo t+1+63 ∨ t < lo t+1+63 by omega)]

theorem pushRight_eq (h : FitsRow Z t f) :
    pushRight t (f origin) (view Z t f) =
      vec B 64 (fun i => f (right (A Z) t (lo (t+1)+i))) := by
  rw [pushRight,view]
  split
  · next he =>
      rw [take_eq h (by decide : 63 ≤ 64), vec_head B 63, ← he,
        Nat.add_zero, right_eq_zero]
      simp only [← Nat.add_assoc, right_eq_succ]
  next he =>
    have hs : lo (t+1) = lo t+1 := (lo_step t).resolve_left (Ne.symm he)
    exact vec_congr fun i _ => by rw [show lo (t+1)+i = lo t+i+1 by omega,right_eq_succ]

theorem dropEdge_eq (h : FitsRow Z t f) :
    dropEdge t (view Z t f) = f (A Z t (if lo t = lo (t+1) then lo t+63 else lo t)) := by
  rw [dropEdge,view]
  split
  · exact Radix.get h (by decide : 63 < 64)
  have he := Radix.get h (by decide : 0 < 64)
  simpa only [atDigit,pow_zero,Nat.div_one,Nat.add_zero] using he

theorem length_le {p : Pair ℤ} (hp : Box (2^51) p) : Column.length p ≤ 2^52 := by
  have h := ordered_range (P := fun _ => p) (n := 1) (fun _ _ => hp)
  obtain ⟨hx,hy⟩ :=
    (((((h.rotate 12 5).rotate 99 20).rotate 399 40).rotate 1599 80).rotate 6399 160)
      0 (by decide)
  change (Radial.final ((ordered p).1,(ordered p).2)).1 ≤ _ at hx
  change (Radial.final ((ordered p).1,(ordered p).2)).2 ≤ _ at hy
  simp only [Column.length,Radial.radius,Nat.shiftRight_eq_div_pow]
  omega

theorem radius_le (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) (j : ℕ) :
    (A Z t j).b ≤ 2^52 := by
  cases t with
  | zero =>
    unfold A
    rw [states]
    split <;> decide
  | succ t =>
    by_cases h : lo (t+1) ≤ j ∧ j < lo (t+1)+count (t+1)
    · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le h.1
      rw [hi,slot_radius Z t (by omega : i < count (t+1))]
      exact length_le (states_box hz hn ht _)
    have he : A Z (t+1) j = origin := by
      apply outside
      unfold count at h
      omega
    rw [he]
    exact Nat.zero_le _

theorem fits_x (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) :
    FitsRow Z t (fun p => code (2^51) p.x) :=
  fun i _ => (code_le (states_box (keep := inside) hz hn ht (lo t+i)).1).trans_lt
    (by decide +kernel)

theorem fits_y (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) :
    FitsRow Z t (fun p => code (2^51) p.y) :=
  fun i _ => (code_le (states_box (keep := inside) hz hn ht (lo t+i)).2).trans_lt
    (by decide +kernel)

theorem fits_b (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) :
    FitsRow Z t Point.b :=
  fun i _ => (radius_le hz hn ht (lo t+i)).trans_lt (by decide +kernel)

end CollatzLocal.Narrow.Trace
end
