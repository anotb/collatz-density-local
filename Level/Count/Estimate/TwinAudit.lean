module

public import Level.Count.Estimate.TwinArithmetic

/-!
# A 128-column window centered on the count

On every step a window either stays fixed or moves one position.
In the first case the highest column has one discarded child. In
the second the discarded child is at the low end. Other children
outside the chosen window have zero parents.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Twin
open ArcInteger
open Trace (states states_step states_formed xy Formed charge pay removedCharge activeCharge variationUnits)
open Five.Baby (origin Point)

def lo (t : ℕ) : ℕ := (t-127)/2

def hi (t : ℕ) : ℕ := min t (lo t+127)

def inside (t j : ℕ) : Bool := decide (lo (t+1) ≤ j ∧ j < lo (t+1)+128)

def count (t : ℕ) : ℕ := min 128 (t+1-lo t)

def lost (t : ℕ) : ℕ := if lo t = lo (t+1) then lo t+128 else lo t

theorem lo_zero : lo 0 = 0 := by decide

theorem lo_step (t : ℕ) : lo (t+1) = lo t ∨ lo (t+1) = lo t+1 := by
  unfold lo
  omega

theorem lo_le (t : ℕ) : lo t ≤ t := by
  unfold lo
  omega

theorem count_le (t : ℕ) : count t ≤ 128 := min_le_left _ _

theorem count_end (t : ℕ) : lo t + count t ≤ t+1 := by
  have h := lo_le t
  unfold count
  omega

theorem lo_le_hi (t : ℕ) : lo t ≤ hi t :=
  le_min (lo_le t) (Nat.le_add_right _ _)

theorem hi_le (t : ℕ) : hi t ≤ t := min_le_left _ _

theorem count_eq (t : ℕ) : lo t + count t = hi t + 1 := by
  have h := lo_le t
  unfold count hi
  omega

theorem count_pos (t : ℕ) : 0 < count t := by
  have h := lo_le_hi t
  have e := count_eq t
  omega

theorem inside_iff {t j : ℕ} (hj : j ≤ t+1) :
    inside t j = true ↔ lo (t+1) ≤ j ∧ j ≤ hi (t+1) := by
  simp only [inside,hi,decide_eq_true_eq]
  omega

theorem window_iff {t j : ℕ} :
    (j ≤ t+1 ∧ inside t j = true) ↔ lo (t+1) ≤ j ∧ j ≤ hi (t+1) := by
  simp only [inside,hi,decide_eq_true_eq]
  omega

variable {Z : Row} {t j i : ℕ}

abbrev A (Z : Row) := states Z inside

theorem outside (h : j < lo t ∨ lo t+128 ≤ j ∨ t < j) :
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

theorem kept (t : ℕ) (hi : i < 128) : inside t (lo (t+1)+i) = true := by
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
      (A Z t (if lo t = lo (t+1) then lo t+127 else lo t)).b := by
  rw [left_eq,lost]
  split
  · rw [show lo t+128 = (lo t+127)+1 by omega,right_eq_succ,
      outside (show lo t+127+1 < lo t ∨ lo t+128 ≤ lo t+127+1 ∨ t < lo t+127+1 by omega)]
    exact Nat.zero_add _
  rw [right_eq_zero]
  exact Nat.add_zero _

theorem cost_lost (Z : Row) (l t : ℕ) :
    pay l (A Z) inside t (lost t) =
      ((A Z t (if lo t = lo (t+1) then lo t+127 else lo t)).b + 1) / 2 := by
  simp only [pay,charge,lost_out,Bool.false_eq_true,↓reduceIte,removedCharge,lost_pair]

theorem no_cost {t j : ℕ} (Z : Row) (l : ℕ) (ho : inside t j = false) (hn : j ≠ lost t) :
    pay l (A Z) inside t j = 0 := by
  have hh : j < lo t ∨ lo t+128 < j := by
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

theorem slot_step (Z : Row) (t : ℕ) (hi : i < 128) :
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
  rw [hl,hr,outside (show j < lo (t+1) ∨ lo (t+1)+128 ≤ j ∨ t+1 < j by omega)]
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

theorem cost_active (Z : Row) (l t : ℕ) (hi : i < 128) :
    let j := lo (t+1)+i
    pay l (A Z) inside t j = activeCharge (right (A Z) t j).b (variationUnits l t (j-1)) := by
  simp only [pay,charge,kept t hi,↓reduceIte]

end CollatzLocal.Narrow.Twin
end

/-!
# Shifting the two parent vectors

Coordinates are stored with bias 2^51 and the radial component has
bias zero. The same shift formulas apply to all three projections.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Twin
open ArcInteger Diagonal Column
open Trace (states states_box Bound)
open Five.Baby (origin Point)

def view (Z : Row) (t : ℕ) (f : Point → ℕ) : ℕ :=
  vec B 128 (fun i => f (A Z t (lo t+i)))

def pushLeft (t fill x : ℕ) : ℕ :=
  if lo t = lo (t+1) then x else x/B + B^127*fill

def pushRight (t fill x : ℕ) : ℕ :=
  if lo t = lo (t+1) then fill + B*(x % B^127) else x

def dropEdge (t x : ℕ) : ℕ :=
  if lo t = lo (t+1) then x/B^127 % B else x % B

variable {Z : Row} {t n j : ℕ} {f : Point → ℕ}

def FitsRow (Z : Row) (t : ℕ) (f : Point → ℕ) : Prop :=
  Radix B 128 (fun i => f (A Z t (lo t+i)))

theorem tail_eq {v : ℕ → ℕ} (h : v 0 < B) :
    vec B 128 v / B = vec B 127 (fun i => v (i+1)) := by
  rw [vec_head B 127, Nat.add_mul_div_left _ _ (by decide : 0 < B), Nat.div_eq_of_lt h,
    Nat.zero_add]

theorem pushLeft_eq (h : FitsRow Z t f) :
    pushLeft t (f origin) (view Z t f) =
      vec B 128 (fun i => f (left (A Z) t (lo (t+1)+i))) := by
  rw [pushLeft,view]
  split
  · next he =>
      simp only [← he,left_eq]
  next he =>
    have hs : lo (t+1) = lo t+1 := (lo_step t).resolve_left (Ne.symm he)
    rw [tail_eq (h 0 (by decide)), vec_tail B 127, hs]
    refine congrArg₂ Nat.add ?_ ?_
    · exact vec_congr fun i _ => by rw [left_eq,show lo t+(i+1) = lo t+1+i by omega]
    rw [left_eq,outside (show lo t+1+127 < lo t ∨ lo t+128 ≤ lo t+1+127 ∨ t < lo t+1+127 by omega)]

theorem pushRight_eq (h : FitsRow Z t f) :
    pushRight t (f origin) (view Z t f) =
      vec B 128 (fun i => f (right (A Z) t (lo (t+1)+i))) := by
  rw [pushRight,view]
  split
  · next he =>
      rw [take_eq h (by decide : 127 ≤ 128), vec_head B 127, ← he,
        Nat.add_zero, right_eq_zero]
      simp only [← Nat.add_assoc, right_eq_succ]
  next he =>
    have hs : lo (t+1) = lo t+1 := (lo_step t).resolve_left (Ne.symm he)
    exact vec_congr fun i _ => by rw [show lo (t+1)+i = lo t+i+1 by omega,right_eq_succ]

theorem dropEdge_eq (h : FitsRow Z t f) :
    dropEdge t (view Z t f) = f (A Z t (if lo t = lo (t+1) then lo t+127 else lo t)) := by
  rw [dropEdge,view]
  split
  · exact Radix.get h (by decide : 127 < 128)
  have he := Radix.get h (by decide : 0 < 128)
  simpa only [atDigit,pow_zero,Nat.div_one,Nat.add_zero] using he

theorem length_le {p : Pair ℤ} (hp : Box (2^51) p) : Column.length p ≤ 2^52 :=
  Trace.length_le hp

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

end CollatzLocal.Narrow.Twin
end

/-!
# Exact packed rows

Store a signed complex row and its upper radii. The rotation row starts
at count lo(t+1)-1. When lo(t+1)=0 the first slot is irrelevant because
the right parent vanishes.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Twin
open ArcInteger Diagonal
open Trace (states Bound states_box xy)
open Column (B Pair packed child Box code)
open Five.Baby (Point origin)

structure Buffer where
  p : Pair ℕ
  m : ℕ

def active (Z : Row) (t i : ℕ) : Pair ℤ := xy (A Z t (lo t+i))

def frame (Z : Row) (t : ℕ) : Buffer :=
  ⟨packed 128 128 (2^51) (active Z t),view Z t Point.b⟩

def parentL (Z : Row) (t i : ℕ) : Pair ℤ := xy (left (A Z) t (lo (t+1)+i))
def parentR (Z : Row) (t i : ℕ) : Pair ℤ := xy (right (A Z) t (lo (t+1)+i))

def angles (Z : Row) (t i : ℕ) : Pair ℤ := xy (Z t (lo (t+1)+i-1))

def rotVec (Z : Row) (t : ℕ) : Pair ℕ := packed 128 128 (2^49) (angles Z t)

def moveL (t : ℕ) (p : Pair ℕ) : Pair ℕ :=
  ⟨pushLeft t (2^51) p.x,pushLeft t (2^51) p.y⟩
def moveR (t : ℕ) (p : Pair ℕ) : Pair ℕ :=
  ⟨pushRight t (2^51) p.x,pushRight t (2^51) p.y⟩

def advanceRow (t : ℕ) (old : Buffer) (z : Pair ℕ) : Buffer :=
  let p := batch (moveL t old.p) (moveR t old.p) z
  ⟨p,magnitude p % B^count (t+1)⟩

def start : Buffer :=
  let base := 2^51 * copies B 128
  ⟨⟨base+2^50,base⟩,2^50⟩

variable {Z : Row} {n t : ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem start_eq (Z : Row) : start = frame Z 0 := by
  have hx : (fun i => code (2^51) (active Z 0 i).x) =
      (fun i => (2^51 : ℕ) + if i = 0 then 2^50 else 0) := by
    funext i
    rw [active,A,states,lo_zero,Nat.zero_add]
    split <;> decide +kernel
  have hy : (fun i => code (2^51) (active Z 0 i).y) = (fun _ => 2^51) := by
    funext i
    rw [active,A,states,lo_zero,Nat.zero_add]
    split <;> decide +kernel
  have hb : (fun i => (A Z 0 (lo 0+i)).b) = (fun i => if i = 0 then 2^50 else 0) := by
    funext i
    rw [A,states,lo_zero,Nat.zero_add]
    split <;> rfl
  let x (i : ℕ) : ℕ := if i = 0 then 2^50 else 0
  have he : vec B 128 x = 2^50 := by
    rw [vec_head B 127]
    have hh : vec B 127 (fun i => x (i+1)) = 0 := by
      unfold vec
      refine Finset.sum_eq_zero fun i hi => ?_
      simp [x]
    rw [hh,Nat.mul_zero,Nat.add_zero]
    rfl
  have hv := copies_eq (by decide : 1 < B) 128 (2^51)
  have hu := add_vec B 128 (fun _ => 2^51) x
  have ha := ((congrArg₂ Nat.add hv he.symm).trans hu).trans (congrArg (vec B 128) hx.symm)
  have hd := hv.trans (congrArg (vec B 128) hy.symm)
  have hm := he.symm.trans (congrArg (vec B 128) hb.symm)
  have hfin := congrArg₂ Buffer.mk (congrArg₂ Pair.mk ha hd) hm
  exact hfin

theorem moveL_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) :
    moveL t (frame Z t).p = packed 128 128 (2^51) (parentL Z t) := by
  have hx := pushLeft_eq (fits_x hz hn ht)
  have hy := pushLeft_eq (fits_y hz hn ht)
  rw [show code (2^51) origin.x = 2^51 by decide +kernel] at hx
  rw [show code (2^51) origin.y = 2^51 by decide +kernel] at hy
  simp only [view,B] at hx hy
  simp only [moveL,frame,packed,active,xy,parentL,hx,hy]

theorem moveR_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) :
    moveR t (frame Z t).p = packed 128 128 (2^51) (parentR Z t) := by
  have hx := pushRight_eq (fits_x hz hn ht)
  have hy := pushRight_eq (fits_y hz hn ht)
  rw [show code (2^51) origin.x = 2^51 by decide +kernel] at hx
  rw [show code (2^51) origin.y = 2^51 by decide +kernel] at hy
  simp only [view,B] at hx hy
  simp only [moveR,frame,packed,active,xy,parentR,hx,hy]

theorem parentL_box (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) (i : ℕ) :
    Box (2^51) (parentL Z t i) := by
  rw [parentL,left_eq]
  exact states_box hz hn ht _

theorem parentR_box (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) (i : ℕ) :
    Box (2^51) (parentR Z t i) := by
  rw [parentR,right]
  split
  · norm_num [Box,xy,origin]
  exact states_box hz hn ht _

theorem packed_congr {n w k : ℕ} {f g : ℕ → Pair ℤ}
    (h : ∀ i < n, f i = g i) : packed w n k f = packed w n k g := by
  rw [packed,packed]
  congr 1
  · exact vec_congr fun i hi => by rw [h i hi]
  · exact vec_congr fun i hi => by rw [h i hi]

theorem parentR_zero (Z : Row) (t : ℕ) {i : ℕ} (hi : i < 128)
    (he : count (t+1) ≤ i) : parentR Z t i = ⟨0,0⟩ := by
  have hj : t+1 < lo (t+1)+i := by
    unfold count at he
    omega
  have ho : A Z t (lo (t+1)+i-1) = origin := outside (Or.inr (Or.inr (by omega)))
  rw [parentR,right,if_neg (by omega),ho]
  rfl

/-- A bounded padding entry has no effect where the right parent is absent. -/
theorem next_coordinates_of (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n)
    {z : ℕ → Pair ℤ} (ha : ∀ i < 128, Box (2^49) (z i))
    (hmatch : ∀ i < count (t+1), z i = angles Z t i) :
    batch (moveL t (frame Z t).p) (moveR t (frame Z t).p) (packed 128 128 (2^49) z) =
      (frame Z (t+1)).p := by
  have he (i : ℕ) (hi : i < 128) :
      active Z (t+1) i = child (parentL Z t i) (parentR Z t i) (z i) := by
    have hs : active Z (t+1) i =
        child (parentL Z t i) (parentR Z t i) (angles Z t i) := slot_step Z t hi
    rw [hs]
    by_cases hc : i < count (t+1)
    · rw [hmatch i hc]
    rw [parentR_zero Z t hi (Nat.le_of_not_gt hc)]
    simp only [child,Column.multiply,zero_mul]
  have hp (i : ℕ) (hi : i < 128) :
      Box (2^51) (child (parentL Z t i) (parentR Z t i) (z i)) := by
    rw [← he i hi]
    exact states_box hz hn ht _
  rw [moveL_eq hz hn ht.le,moveR_eq hz hn ht.le,batch_eq
    (fun i _ => parentL_box hz hn ht.le i) (fun i _ => parentR_box hz hn ht.le i) ha hp]
  exact (packed_congr he).symm

theorem next_coordinates (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n)
    (ha : ∀ i < 128, Box (2^49) (angles Z t i)) :
    batch (moveL t (frame Z t).p) (moveR t (frame Z t).p) (rotVec Z t) =
      (frame Z (t+1)).p :=
  next_coordinates_of hz hn ht ha (fun _ _ => rfl)

theorem next_radius (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n) :
    magnitude (frame Z (t+1)).p % B^count (t+1) = (frame Z (t+1)).m := by
  have he : ∀ i < 128, Box (2^51) (active Z (t+1) i) := fun i _ => states_box hz hn ht _
  have hr : Radix B 128 (fun i => Column.length (active Z (t+1) i)) :=
    fun i hi => (length_le (he i hi)).trans_lt (by decide +kernel)
  simp only [frame,magnitude_eq he,take_eq hr (count_le _),view]
  rw [pad_eq (count_le _)]
  refine vec_congr fun i _ => ?_
  split
  · exact (slot_radius Z t (by assumption)).symm
  rw [slot_zero Z (t+1) (by omega : count (t+1) ≤ i)]
  rfl

theorem advanceRow_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n)
    (ha : ∀ i < 128, Box (2^49) (angles Z t i)) :
    advanceRow t (frame Z t) (rotVec Z t) = frame Z (t+1) := by
  simp only [advanceRow, next_coordinates hz hn ht ha, next_radius hz hn ht]

theorem advanceRow_of (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n)
    {z : ℕ → Pair ℤ} (ha : ∀ i < 128, Box (2^49) (z i))
    (hmatch : ∀ i < count (t+1), z i = angles Z t i) :
    advanceRow t (frame Z t) (packed 128 128 (2^49) z) = frame Z (t+1) := by
  simp only [advanceRow, next_coordinates_of hz hn ht ha hmatch, next_radius hz hn ht]

def paddedAngles (Z : Row) (t i : ℕ) : Pair ℤ :=
  if i < count (t+1) then angles Z t i else ⟨0,0⟩

def rotVecPadded (Z : Row) (t : ℕ) : Pair ℕ :=
  packed 128 128 (2^49) (paddedAngles Z t)

theorem advanceRowPadded_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n) :
    advanceRow t (frame Z t) (rotVecPadded Z t) = frame Z (t+1) := by
  apply advanceRow_of (z := paddedAngles Z t) hz hn ht
  · intro i _
    rw [paddedAngles]
    split
    · have hh := count_end (t+1)
      exact hz.box ht (by omega : lo (t+1)+i-1 ≤ t)
    norm_num [Box]
  exact fun i hi => by rw [paddedAngles,if_pos hi]

end CollatzLocal.Narrow.Twin
end

/-!
# Packed local error vectors

The billed amount at a retained slot is 3 plus the top part of a
product of the right parent radius and the rotation tolerance. The only
other amount is half of one edge radius, rounded upward.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Twin
open ArcInteger Diagonal Finset
open Trace (Bound pay charge activeCharge removedCharge variationUnits)
open Column (B Pair Box packed)
open Five.Baby (Point origin)

def variations (l t : ℕ) : ℕ :=
  vec B 128 (fun i => variationUnits l t (lo (t+1)+i-1))

def localFees (t m v : ℕ) : ℕ :=
  let x := product (pushRight t 0 m) v
  3 * copies B 128 + Diagonal.drop 128 128 49 x

def bill (t m v : ℕ) : ℕ :=
  B^lo (t+1) * (localFees t m v % B^count (t+1)) +
    B^lost t * ((dropEdge t m + 1)/2)

theorem variation_cap (l t j : ℕ) : variationUnits l t j ≤ 2*R48+256 := by
  unfold variationUnits
  omega

theorem active_cap {b : ℕ} (hb : b ≤ 2^52) (l t j : ℕ) :
    activeCharge b (variationUnits l t j) ≤ 2^53 := by
  have he := Nat.mul_le_mul hb (variation_cap l t j)
  unfold activeCharge R48 at *
  omega

variable {Z : Row} {t n : ℕ}

theorem right_cap (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) (j : ℕ) :
    (right (A Z) t j).b ≤ 2^52 := by
  rw [right]
  split
  · exact Nat.zero_le _
  exact radius_le hz hn ht _

theorem pay_cap (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) (l j : ℕ) :
    pay l (A Z) inside t j ≤ 2^53 := by
  have hi := right_cap hz hn ht j
  rw [pay,charge]
  split
  · exact active_cap hi _ _ _
  rw [removedCharge,left_eq]
  have he := radius_le hz hn ht j
  omega

theorem numericFees {f g : ℕ → ℕ} {x y : ℕ} (hx : x = vec B 128 f) (hy : y = vec B 128 g)
    (ha : ∀ i < 128, f i ≤ 2^54) (hb : ∀ i < 128, g i ≤ 2^54) :
    3 * copies B 128 + Diagonal.drop 128 128 49 (product x y) =
      vec B 128 (fun i => activeCharge (f i) (g i)) := by
  have hc : ∀ i < 128, ∀ j < 128, f i * g j < B := fun i hi j hj =>
    (Nat.mul_le_mul (ha i hi) (hb j hj)).trans_lt (by decide +kernel)
  have hd : Radix B 128 g := fun i hi => (hb i hi).trans_lt (by decide +kernel)
  simp only [activeCharge,show 2*R48 = 2^49 by decide +kernel]
  rw [hx,hy,product_eq ha hb,times_eq (by decide : 0 < 128)
    (by decide) hd hc,drop_eq (by decide : 0 < 128) (by decide)
    (fun i hi => hc i hi i hi),copies_eq (by decide : 1 < B),add_vec]

theorem pushedRadius (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) :
    pushRight t 0 (frame Z t).m =
      vec B 128 (fun i => (right (A Z) t (lo (t+1)+i)).b) := by
  have he := pushRight_eq (fits_b hz hn ht)
  simp only [frame,origin] at he ⊢
  exact he

theorem localFees_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) (l : ℕ) :
    localFees t (frame Z t).m (variations l t) =
      vec B 128 (fun i => pay l (A Z) inside t (lo (t+1)+i)) := by
  let f (i : ℕ) := (right (A Z) t (lo (t+1)+i)).b
  let g (i : ℕ) := variationUnits l t (lo (t+1)+i-1)
  have ha : ∀ i < 128, f i ≤ 2^54 := fun i _ =>
    (right_cap hz hn ht (lo (t+1)+i)).trans (by decide +kernel)
  have hb : ∀ i < 128, g i ≤ 2^54 := fun i _ =>
    (variation_cap l t (lo (t+1)+i-1)).trans (by decide +kernel)
  have hy : variations l t = vec B 128 g := rfl
  have he := numericFees (pushedRadius hz hn ht) hy ha hb
  have hf : vec B 128 (fun i => activeCharge (f i) (g i)) =
      vec B 128 (fun i => pay l (A Z) inside t (lo (t+1)+i)) :=
    vec_congr fun i hi => (cost_active Z l t hi).symm
  exact he.trans hf

theorem translate {p r m : ℕ} (he : p+r ≤ m) (f : ℕ → ℕ) :
    B^p * vec B r (fun i => f (p+i)) =
      vec B m (fun i => if p ≤ i ∧ i < p+r then f i else 0) := by
  let g (i : ℕ) := if p ≤ i ∧ i < p+r then f i else 0
  have hh : vec B p g = 0 := by
    unfold vec
    refine sum_eq_zero fun i hi => ?_
    simp [g,not_le.mpr (mem_range.mp hi)]
  have ht : vec B r (fun i => g (p+i)) = vec B r (fun i => f (p+i)) :=
    vec_congr fun i hi => if_pos (by omega)
  have hk : vec B (p+r) g = vec B m g := by
    rw [pad_eq he]
    exact vec_congr fun i _ => by unfold g; split_ifs <;> omega
  change _ = vec B m g
  rw [← hk,add_prefix,hh,Nat.zero_add,ht]

theorem isolated (p m x : ℕ) (h : m ≤ p → x = 0) :
    B^p*x = vec B m (fun i => if p = i then x else 0) := by
  by_cases hp : p < m
  · simp [vec,mul_ite,Finset.mem_range,hp]
  rw [h (by omega)]
  simp [vec]

theorem bill_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n) (l : ℕ) :
    bill t (frame Z t).m (variations l t) =
      vec B (t+2) (pay l (A Z) inside t) := by
  let q := pay l (A Z) inside t
  have hr : Radix B 128 (fun i => q (lo (t+1)+i)) :=
    fun _ _ => (pay_cap hz hn ht.le l _).trans_lt (by decide +kernel)
  have he : (dropEdge t (frame Z t).m + 1)/2 = q (lost t) := by
    change (dropEdge t (view Z t Point.b)+1)/2 = _
    rw [dropEdge_eq (fits_b hz hn ht.le)]
    exact (cost_lost Z l t).symm
  have hs : t+2 ≤ lost t → q (lost t) = 0 := by
    intro h
    unfold q
    rw [cost_lost, outside]
    · rfl
    have hl := lo_le t
    unfold lost at h
    by_cases hi : lo t = lo (t+1)
    · rw [if_pos hi] at h ⊢
      omega
    rw [if_neg hi] at h ⊢
    omega
  rw [bill,localFees_eq hz hn ht.le,he]
  change B^lo (t+1) * (vec B 128 (fun i => q (lo (t+1)+i)) % B^count (t+1)) +
    B^lost t * q (lost t) = vec B (t+2) q
  rw [take_eq hr (count_le _), translate (count_end (t+1)) q, isolated _ _ _ hs,add_vec]
  refine vec_congr fun i hi => ?_
  have hx : inside t i = true ↔ lo (t+1) ≤ i ∧ i < lo (t+1)+count (t+1) := by
    simp only [inside,decide_eq_true_eq,count]
    omega
  by_cases hi' : lost t = i
  · subst i
    rw [if_pos rfl,if_neg (mt hx.mpr (by rw [lost_out]; decide)),Nat.zero_add]
  rw [if_neg hi',Nat.add_zero]
  split
  · rfl
  exact (no_cost Z l (by simpa only [Bool.not_eq_true] using mt hx.mp (by assumption))
    (Ne.symm hi')).symm

end CollatzLocal.Narrow.Twin
end

/-!
# One dot product for an entire triangular trace

Keep a single nonnegative debit for each count. Once the terminal
row is known add its upper radii, pair the result with the reversed
price vector, and extract the middle coefficient. The 128-bit digits
hold even the sum of 295 worst-case products.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Twin
open ArcInteger Diagonal Finset
open Trace (Bound pay)
open Column (B Pair Box packed)

def debt (Z : Row) (l : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,j => (if j ≤ t then debt Z l t j else 0) + pay l (A Z) inside t j

def total (Z : Row) (l n j : ℕ) : ℕ := (A Z n j).b + debt Z l n j

theorem debt_sum (Z : Row) (l n : ℕ) (w : ℕ → ℕ) :
    tally (fun t => tally (fun j => pay l (A Z) inside t j * w j) (t+2)) n =
      ∑ j ∈ range (n+1), debt Z l n j * w j := by
  induction n with
  | zero => simp [tally,debt]
  | succ n ih =>
    rw [tally,ih,tally_eq]
    simp only [debt,add_mul,sum_add_distrib]
    refine congrArg (· + ∑ j ∈ range (n+2), pay l (A Z) inside n j * w j) ?_
    rw [sum_range_succ (fun j => (if j ≤ n then debt Z l n j else 0)*w j)]
    simp only [show ¬ n+1 ≤ n by omega, ↓reduceIte,zero_mul,add_zero]
    exact sum_congr rfl fun j hj => by rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]

variable {Z : Row} {t n : ℕ}

theorem debt_cap (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) (l j : ℕ) :
    debt Z l t j ≤ t*2^53 := by
  induction t with
  | zero => simp [debt]
  | succ t ih =>
    rw [debt, Nat.succ_mul]
    refine Nat.add_le_add ?_ (pay_cap hz hn (by omega) _ _)
    split
    · exact ih (by omega)
    exact Nat.zero_le _

theorem total_cap (hz : Bound n Z) (hn : n ≤ 294) (l j : ℕ) :
    total Z l n j ≤ 295*2^53 := by
  have ha := radius_le hz hn le_rfl j
  have hb := debt_cap hz hn le_rfl l j
  unfold total
  omega

structure Ticket where
  buf : Buffer
  debt : ℕ

def ticket (Z : Row) (l t : ℕ) : Ticket :=
  ⟨frame Z t,vec B (t+1) (debt Z l t)⟩

def initial : Ticket := ⟨start,0⟩

def step (t : ℕ) (old : Ticket) (z : Pair ℕ) (v : ℕ) : Ticket :=
  ⟨advanceRow t old.buf z, old.debt + bill t old.buf.m v⟩

def close (n : ℕ) (a : Ticket) : ℕ :=
  B^lo n * (a.buf.m % B^count n) + a.debt

def finalPrice (n : ℕ) (a : Ticket) (w : ℕ) : ℕ := dot B 295 (close n a) w

theorem initial_eq (Z : Row) (l : ℕ) : initial = ticket Z l 0 := by
  have hz : vec B (0+1) (debt Z l 0) = 0 := by simp [vec,debt]
  rw [initial,ticket,start_eq Z,hz]

theorem step_of_row (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n) (l : ℕ)
    {z : Pair ℕ} (hrow : advanceRow t (frame Z t) z = frame Z (t+1)) :
    step t (ticket Z l t) z (variations l t) = ticket Z l (t+1) := by
  have he : vec B (t+1) (debt Z l t) + vec B (t+2) (pay l (A Z) inside t) =
      vec B (t+2) (debt Z l (t+1)) := by
    rw [pad_eq (Nat.le_succ (t+1)),add_vec]
    refine vec_congr fun i _ => ?_
    simp only [debt,Nat.lt_succ_iff]
  simp only [step,ticket,hrow,bill_eq hz hn ht l,he]

theorem step_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n) (l : ℕ)
    (ha : ∀ i < 128, Box (2^49) (angles Z t i)) :
    step t (ticket Z l t) (rotVec Z t) (variations l t) = ticket Z l (t+1) :=
  step_of_row hz hn ht l (advanceRow_eq hz hn ht ha)

theorem step_of (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n) (l : ℕ)
    {z : ℕ → Pair ℤ} (ha : ∀ i < 128, Box (2^49) (z i))
    (hmatch : ∀ i < count (t+1), z i = angles Z t i) :
    step t (ticket Z l t) (packed 128 128 (2^49) z) (variations l t) = ticket Z l (t+1) :=
  step_of_row hz hn ht l (advanceRow_of hz hn ht ha hmatch)

theorem stepPadded_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n) (l : ℕ) :
    step t (ticket Z l t) (rotVecPadded Z t) (variations l t) = ticket Z l (t+1) :=
  step_of_row hz hn ht l (advanceRowPadded_eq hz hn ht)

theorem terminal_eq (hz : Bound n Z) (hn : n ≤ 294) :
    B^lo n * ((frame Z n).m % B^count n) = vec B (n+1) (fun j => (A Z n j).b) := by
  let f (j : ℕ) := (A Z n j).b
  have he : B^lo n * ((frame Z n).m % B^count n) = vec B (n+1) f := by
    change B^lo n * (vec B 128 (fun i => f (lo n + i)) % B^count n) = _
    rw [take_eq (fits_b hz hn le_rfl) (count_le _), translate (count_end n) f]
    refine vec_congr fun j hj => ?_
    split
    · rfl
    have hl : A Z n j = Five.Baby.origin := by
      apply outside
      unfold count at *
      omega
    unfold f
    rw [hl]
    rfl
  exact he

theorem close_eq (hz : Bound n Z) (hn : n ≤ 294) (l : ℕ) :
    close n (ticket Z l n) = vec B (n+1) (total Z l n) := by
  simp only [close,ticket,terminal_eq hz hn,add_vec]
  rfl

end CollatzLocal.Narrow.Twin
end
