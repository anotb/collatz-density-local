module

public import Level.Count.Arc.ArcPartition
public import Level.Count.Arc.ArcRows

/-!
# Exact comparison prices for all active depths

Prices are expressed in units of 2^(-28). Every row stores all 295
columns in reverse order. To certify a row take the larger of the new
base price and the price for all subsequent depths.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger Column Diagonal
open Five.Baby (checkTo checkTo_sound)

set_option maxRecDepth 4096

def digits (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => basePrice s n + B * digits s n

theorem digits_eq (s n : ℕ) : digits s n = vec B n (reverse n (basePrice s)) := by
  induction n with
  | zero => simp [digits,vec]
  | succ n ih =>
    rw [digits,ih,vec_head]
    have h₀ : reverse (n+1) (basePrice s) 0 = basePrice s n := by
      rw [reverse,Nat.add_sub_cancel,Nat.sub_zero]
    have h₁ : (fun i => reverse (n+1) (basePrice s) (i+1)) = reverse n (basePrice s) := by
      funext i
      simp only [reverse, Nat.add_sub_cancel,show n-(i+1) = n-1-i by omega]
    rw [h₀,h₁]

def Price (s x : ℕ) : Prop :=
  ∃ w : ℕ → ℕ, x = vec B 295 (reverse 295 w) ∧
    ∀ j < 295, w j ≤ 2^58 ∧ ∀ d, s ≤ d → d ≤ 176 → basePrice d j ≤ w j

theorem Price.end : Price 177 0 := by
  refine ⟨fun _ => 0,?_,fun _ _ => ⟨Nat.zero_le _,fun _ _ _ => by omega⟩⟩
  simp [reverse,vec]

def validPrice (s next cur : ℕ) : Bool :=
  checkTo (fun j => decide (basePrice s j ≤ 2^58)) 295 &&
    maximum 128 295 (digits s 295) next == cur

theorem Price.step {s x y : ℕ} (hp : Price (s+1) x)
    (h : validPrice s x y = true) : Price s y := by
  obtain ⟨w,hx,hw⟩ := hp
  simp only [validPrice,Bool.and_eq_true,beq_iff_eq] at h
  have hs (j : ℕ) (hj : j < 295) : basePrice s j ≤ 2^58 :=
    of_decide_eq_true (checkTo_sound (f := fun j => decide (basePrice s j ≤ 2^58))
      (n := 295) h.1 hj)
  have hb : Radix (2^127) 295 (reverse 295 (basePrice s)) := by
    intro i _
    exact (hs (295-1-i) (by omega)).trans_lt (by decide +kernel)
  have hc : Radix (2^127) 295 (reverse 295 w) := by
    intro i _
    exact (hw (295-1-i) (by omega)).1.trans_lt (by decide +kernel)
  refine ⟨fun j => max (basePrice s j) (w j),?_,?_⟩
  · exact h.2.symm.trans ((congrArg₂ (maximum 128 295) (digits_eq s 295) hx).trans
      (maximum_eq hb hc))
  intro j hj
  refine ⟨max_le (hs j hj) (hw j hj).1,?_⟩
  intro d hd hd'
  rcases eq_or_lt_of_le hd with rfl | lt
  · exact le_max_left _ _
  exact le_max_of_le_right ((hw j hj).2 d lt hd')

theorem ceiling_le {s j n w : ℕ} (h : ∀ d, s ≤ d → d ≤ s+n → basePrice d j ≤ w) :
    ceiling s j n ≤ w := by
  induction n with
  | zero => exact h _ le_rfl le_rfl
  | succ n ih =>
    rw [ceiling]
    exact max_le (h _ (by omega) le_rfl) (ih fun d hd hu => h d hd (by omega))

theorem Price.unpack {s x : ℕ} (h : Price s x) (hs : s ≤ 176) :
    ∃ w : ℕ → ℕ, x = vec B 295 (reverse 295 w) ∧
      ∀ j < 295, weights s j ≤ w j ∧ w j ≤ 2^58 := by
  obtain ⟨w,he,hw⟩ := h
  refine ⟨w,he,fun j hj => ⟨?_,(hw j hj).1⟩⟩
  exact ceiling_le fun d hd hu => (hw j hj).2 d hd (by omega)

def priceBlock (table : ℕ → ℕ) (s n : ℕ) : Bool :=
  checkTo (fun i => validPrice (s+i) (table (s+i+1)) (table (s+i))) n

theorem priceBlock_valid {table : ℕ → ℕ} {s n : ℕ}
    (h : priceBlock table s n = true) (hp : Price (s+n) (table (s+n))) :
    ∀ d, s ≤ d → d ≤ s+n → Price d (table d) := by
  have hs (i : ℕ) (hi : i < n) : validPrice (s+i) (table (s+i+1)) (table (s+i)) = true :=
    checkTo_sound (f := fun i => validPrice (s+i) (table (s+i+1)) (table (s+i)))
      (n := n) h hi
  intro d hd ht
  refine Nat.decreasingInduction (motive := fun k _ => s ≤ k → Price k (table k))
    ?_ (fun _ => hp) ht hd
  intro k hlt ih hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact Price.step (ih (by omega)) (hs i (by omega))

end CollatzLocal.Narrow.Trace
end

/-!
# Exact packed rows

Store a signed complex row and its upper radii. The rotation row starts
at count lo(t+1)-1. When lo(t+1)=0 the first slot is irrelevant because
the right parent vanishes.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger Diagonal Column
open Five.Baby (Point origin)

structure Buffer where
  p : Pair ℕ
  m : ℕ

def active (Z : Row) (t i : ℕ) : Pair ℤ := xy (A Z t (lo t+i))

def frame (Z : Row) (t : ℕ) : Buffer :=
  ⟨packed 128 64 (2^51) (active Z t),view Z t Point.b⟩

def parentL (Z : Row) (t i : ℕ) : Pair ℤ := xy (left (A Z) t (lo (t+1)+i))
def parentR (Z : Row) (t i : ℕ) : Pair ℤ := xy (right (A Z) t (lo (t+1)+i))

def angles (Z : Row) (t i : ℕ) : Pair ℤ := xy (Z t (lo (t+1)+i-1))

def rotVec (Z : Row) (t : ℕ) : Pair ℕ := packed 128 64 (2^49) (angles Z t)

def moveL (t : ℕ) (p : Pair ℕ) : Pair ℕ :=
  ⟨pushLeft t (2^51) p.x,pushLeft t (2^51) p.y⟩
def moveR (t : ℕ) (p : Pair ℕ) : Pair ℕ :=
  ⟨pushRight t (2^51) p.x,pushRight t (2^51) p.y⟩

def advanceRow (t : ℕ) (old : Buffer) (z : Pair ℕ) : Buffer :=
  let p := batch (moveL t old.p) (moveR t old.p) z
  ⟨p,magnitude 64 p % B^count (t+1)⟩

def start : Buffer :=
  let base := 2^51 * copies B 64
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
  have he : vec B 64 x = 2^50 := by
    rw [vec_head B 63]
    have hh : vec B 63 (fun i => x (i+1)) = 0 := by
      unfold vec
      refine Finset.sum_eq_zero fun i hi => ?_
      simp [x]
    rw [hh,Nat.mul_zero,Nat.add_zero]
    rfl
  have hv := copies_eq (by decide : 1 < B) 64 (2^51)
  have hu := add_vec B 64 (fun _ => 2^51) x
  have ha := ((congrArg₂ Nat.add hv he.symm).trans hu).trans (congrArg (vec B 64) hx.symm)
  have hd := hv.trans (congrArg (vec B 64) hy.symm)
  have hm := he.symm.trans (congrArg (vec B 64) hb.symm)
  have hfin := congrArg₂ Buffer.mk (congrArg₂ Pair.mk ha hd) hm
  exact hfin

theorem moveL_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) :
    moveL t (frame Z t).p = packed 128 64 (2^51) (parentL Z t) := by
  have hx := pushLeft_eq (fits_x hz hn ht)
  have hy := pushLeft_eq (fits_y hz hn ht)
  rw [show code (2^51) origin.x = 2^51 by decide +kernel] at hx
  rw [show code (2^51) origin.y = 2^51 by decide +kernel] at hy
  simp only [view,B] at hx hy
  simp only [moveL,frame,packed,active,xy,parentL,hx,hy]

theorem moveR_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) :
    moveR t (frame Z t).p = packed 128 64 (2^51) (parentR Z t) := by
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

theorem next_coordinates (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n)
    (ha : ∀ i < 64, Box (2^49) (angles Z t i)) :
    batch (moveL t (frame Z t).p) (moveR t (frame Z t).p) (rotVec Z t) =
      (frame Z (t+1)).p := by
  have he (i : ℕ) (hi : i < 64) :
      active Z (t+1) i = child (parentL Z t i) (parentR Z t i) (angles Z t i) :=
    slot_step Z t hi
  have hp (i : ℕ) (hi : i < 64) :
      Box (2^51) (child (parentL Z t i) (parentR Z t i) (angles Z t i)) := by
    rw [← he i hi]
    exact states_box hz hn ht _
  rw [moveL_eq hz hn ht.le,moveR_eq hz hn ht.le,rotVec,batch_eq
    (fun i _ => parentL_box hz hn ht.le i) (fun i _ => parentR_box hz hn ht.le i) ha hp]
  exact (packed_congr he).symm

theorem next_radius (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n) :
    magnitude 64 (frame Z (t+1)).p % B^count (t+1) = (frame Z (t+1)).m := by
  have he : ∀ i < 64, Box (2^51) (active Z (t+1) i) := fun i _ => states_box hz hn ht _
  have hr : Radix B 64 (fun i => Column.length (active Z (t+1) i)) :=
    fun i hi => (length_le (he i hi)).trans_lt (by decide +kernel)
  simp only [frame,magnitude_eq he,take_eq hr (count_le _),view]
  rw [pad_eq (count_le _)]
  refine vec_congr fun i _ => ?_
  split
  · exact (slot_radius Z t (by assumption)).symm
  rw [slot_zero Z (t+1) (by omega : count (t+1) ≤ i)]
  rfl

theorem advanceRow_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n)
    (ha : ∀ i < 64, Box (2^49) (angles Z t i)) :
    advanceRow t (frame Z t) (rotVec Z t) = frame Z (t+1) := by
  simp only [advanceRow, next_coordinates hz hn ht ha, next_radius hz hn ht]

theorem rotBox {b h r u i l : ℕ} {neg : Bool}
    (hf : LiftCycle.Fits h neg r b) (ht : t < u+h) (j : ℕ) :
    Box (2^49) (xy (rotation i l u neg r t j)) := by
  let p := rotation i l u neg r t j
  have he := rotation_close hf ht i l j
  have hu := norm_le_norm_sub_add (value R48 p) (circle (angle (centre i l) u b t j))
  rw [norm_sub_rev,show ‖circle (angle (centre i l) u b t j)‖ = 1 from
      Complex.norm_exp_I_mul_ofReal _] at hu
  have hp : ‖value R48 p‖ ≤ 2 :=
    (hu.trans (add_le_add he le_rfl)).trans (by norm_num [R48])
  apply box_of_norm
  simp only [value,norm_div,Complex.norm_natCast] at hp ⊢
  have hn := (div_le_iff₀ r48_pos).mp hp
  norm_num [R48] at hn ⊢
  exact hn

end CollatzLocal.Narrow.Trace
end

/-!
# Packed local error vectors

The billed amount at a retained slot is 3 plus the top part of a
product of the right parent radius and the rotation tolerance. The only
other amount is half of one edge radius, rounded upward.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger Diagonal Column Finset
open Five.Baby (Point origin)

def variations (l t : ℕ) : ℕ :=
  vec B 64 (fun i => variationUnits l t (lo (t+1)+i-1))

def localFees (t m v : ℕ) : ℕ :=
  let x := product64 (pushRight t 0 m) v
  3 * copies B 64 + Diagonal.drop 128 64 49 x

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

theorem numericFees {f g : ℕ → ℕ} {x y : ℕ} (hx : x = vec B 64 f) (hy : y = vec B 64 g)
    (ha : ∀ i < 64, f i ≤ 2^54) (hb : ∀ i < 64, g i ≤ 2^54) :
    3 * copies B 64 + Diagonal.drop 128 64 49 (product64 x y) =
      vec B 64 (fun i => activeCharge (f i) (g i)) := by
  have hc : ∀ i < 64, ∀ j < 64, f i * g j < B := fun i hi j hj =>
    (Nat.mul_le_mul (ha i hi) (hb j hj)).trans_lt (by decide +kernel)
  have hd : Radix B 64 g := fun i hi => (hb i hi).trans_lt (by decide +kernel)
  simp only [activeCharge,show 2*R48 = 2^49 by decide +kernel]
  rw [hx,hy,product64_eq ha hb,times_eq (by decide : 0 < 128)
    (by decide) hd hc,drop_eq (by decide : 0 < 128) (by decide)
    (fun i hi => hc i hi i hi),copies_eq (by decide : 1 < B),add_vec]

theorem pushedRadius (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) :
    pushRight t 0 (frame Z t).m =
      vec B 64 (fun i => (right (A Z) t (lo (t+1)+i)).b) := by
  have he := pushRight_eq (fits_b hz hn ht)
  simp only [frame,origin] at he ⊢
  exact he

theorem localFees_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) (l : ℕ) :
    localFees t (frame Z t).m (variations l t) =
      vec B 64 (fun i => pay l (A Z) inside t (lo (t+1)+i)) := by
  let f (i : ℕ) := (right (A Z) t (lo (t+1)+i)).b
  let g (i : ℕ) := variationUnits l t (lo (t+1)+i-1)
  have ha : ∀ i < 64, f i ≤ 2^54 := fun i _ =>
    (right_cap hz hn ht (lo (t+1)+i)).trans (by decide +kernel)
  have hb : ∀ i < 64, g i ≤ 2^54 := fun i _ =>
    (variation_cap l t (lo (t+1)+i-1)).trans (by decide +kernel)
  have hy : variations l t = vec B 64 g := rfl
  have he := numericFees (pushedRadius hz hn ht) hy ha hb
  have hf : vec B 64 (fun i => activeCharge (f i) (g i)) =
      vec B 64 (fun i => pay l (A Z) inside t (lo (t+1)+i)) :=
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
  have hr : Radix B 64 (fun i => q (lo (t+1)+i)) :=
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
  change B^lo (t+1) * (vec B 64 (fun i => q (lo (t+1)+i)) % B^count (t+1)) +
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

end CollatzLocal.Narrow.Trace
end

/-!
# One dot product for an entire triangular trace

Keep a single nonnegative debit for each count. Once the terminal
row is known add its upper radii, pair the result with the reversed
price vector, and extract the middle coefficient. The 128-bit digits
hold even the sum of 295 worst-case products.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger Diagonal Column Finset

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

theorem expense_eq (Z : Row) (s l n : ℕ) :
    expense s l n Z inside = ∑ j ∈ range (n+1), total Z l n j * weights s j := by
  unfold expense debit total
  rw [tally_eq,debt_sum]
  simp only [A,add_mul,sum_add_distrib]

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

theorem step_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n) (l : ℕ)
    (ha : ∀ i < 64, Box (2^49) (angles Z t i)) :
    step t (ticket Z l t) (rotVec Z t) (variations l t) = ticket Z l (t+1) := by
  have he : vec B (t+1) (debt Z l t) + vec B (t+2) (pay l (A Z) inside t) =
      vec B (t+2) (debt Z l (t+1)) := by
    rw [pad_eq (Nat.le_succ (t+1)),add_vec]
    refine vec_congr fun i _ => ?_
    simp only [debt,Nat.lt_succ_iff]
  simp only [step,ticket,advanceRow_eq hz hn ht ha,bill_eq hz hn ht l,he]

theorem close_eq (hz : Bound n Z) (hn : n ≤ 294) (l : ℕ) :
    close n (ticket Z l n) = vec B (n+1) (total Z l n) := by
  let f (j : ℕ) := (A Z n j).b
  have he : B^lo n * ((frame Z n).m % B^count n) = vec B (n+1) f := by
    change B^lo n * (vec B 64 (fun i => f (lo n + i)) % B^count n) = _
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
  simp only [close,ticket,he,add_vec]
  rfl

theorem finalPrice_ge {s x : ℕ} (hz : Bound n Z) (hn : n ≤ 294) (l : ℕ)
    (hp : Price s x) (hs : s ≤ 176) :
    expense s l n Z inside ≤ finalPrice n (ticket Z l n) x := by
  obtain ⟨w,hx,hw⟩ := hp.unpack hs
  let f (i : ℕ) := if i < n+1 then total Z l n i else 0
  have hf (i : ℕ) : f i ≤ 295*2^53 := by
    unfold f
    split
    · exact total_cap hz hn l _
    exact Nat.zero_le _
  have hc : ∀ i < 295, ∀ j < 295, f i * w j ≤ 295*2^53*2^58 :=
    fun i _ j hj => Nat.mul_le_mul (hf i) (hw j hj).2
  rw [finalPrice,hx,close_eq hz hn, pad_eq (by omega : n+1 ≤ 295),expense_eq]
  change _ ≤ dot B 295 (vec B 295 f) _
  rw [dot_eq (by decide) hc (by decide +kernel)]
  refine le_trans ?_ (sum_le_sum_of_subset (f := fun j => f j * w j)
    (range_mono (by omega : n+1 ≤ 295)))
  refine sum_le_sum fun j hj => ?_
  have h := mem_range.mp hj
  change total Z l n j * weights s j ≤ f j * w j
  rw [show f j = total Z l n j from if_pos h]
  exact Nat.mul_le_mul_left _ (hw j (by omega)).1

theorem Branch.of_ticket {s i l u h r x : ℕ} {neg : Bool}
    (hu : u ≤ 277) (hs : s ≤ 176) (hp : Price s x)
    (hn : n ≤ u+h) (hn' : n ≤ u+17)
    (hb : 1000 * finalPrice n (ticket (rotation i l u neg r) l n) x ≤
      discount u * (2^50 * 2^28)) : Branch s i l u h neg r := by
  intro b hf
  have hz := rotation_bound (i := i) (l := l) hf hn
  have he := finalPrice_ge hz (by omega) l hp hs
  exact Branch.of_expense hn hn' ((Nat.mul_le_mul_left _ he).trans hb) b hf

end CollatzLocal.Narrow.Trace
end

/-!
# Packed midpoint rotations

The transform of a lift is the product of a row depending on the
angular interval only and a row read from a cyclic dyadic table.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open Column Diagonal ArcInteger LiftCycle
open Five.Baby (Point)

def rescale (x : ℕ) : ℕ :=
  Diagonal.drop 128 64 48 x - (2^53-2^49) * copies B 64

def combine (p q : Pair ℕ) : Pair ℕ :=
  let c := batchMul (2^49) (2^49) p q
  ⟨rescale c.x,rescale c.y⟩

def phases (P : ℕ → Point) : Pair ℕ :=
  packed 128 64 (2^49) (fun i => xy (P i))

def baseVec (i l t : ℕ) : Pair ℕ :=
  phases fun j => base i l t (lo (t+1)+j-1)

def twistVec (h : ℕ) (neg : Bool) (r t : ℕ) : Pair ℕ :=
  phases fun j => twist h neg r (lo (t+1)+j-1)

def phaseVec (i l u : ℕ) (neg : Bool) (r t : ℕ) : Pair ℕ :=
  if t < u then baseVec i l t
  else combine (baseVec i l t) (twistVec (t+1-u) neg r t)

private theorem rescale_code {a b : ℤ} (ha : |a| ≤ (8*2^49*2^49 : ℕ))
    (hb : |b| ≤ (2^49 : ℕ)) (he : b = (2*a)/2^49) :
    code (8*2^49*2^49) a / 2^48 = (2^53-2^49) + code (2^49) b := by
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_ediv,Nat.cast_add, Nat.cast_mul]
  rw [code_cast ha,code_cast hb]
  push_cast
  omega

private theorem rescale_eq {f g : ℕ → ℤ} (hf : ∀ i < 64, |f i| ≤ (8*2^49*2^49 : ℕ))
    (hg : ∀ i < 64, |g i| ≤ (2^49 : ℕ))
    (he : ∀ i < 64, g i = 2*f i/2^49) :
    rescale (vec B 64 (fun i => code (8*2^49*2^49) (f i))) =
      vec B 64 (fun i => code (2^49) (g i)) := by
  have hr : Radix B 64 (fun i => code (8*2^49*2^49) (f i)) :=
    fun i hi => (code_le (hf i hi)).trans_lt (by decide +kernel)
  rw [rescale,drop_eq (by decide : 0 < 128) (by decide) hr,
    copies_eq (by decide : 1 < B)]
  have hd := vec_congr (n := 64) (b := B)
    (f := fun i => code (8*2^49*2^49) (f i) / 2^48)
    (g := fun i => (2^53-2^49)+code (2^49) (g i))
    (fun i hi => rescale_code (hf i hi) (hg i hi) (he i hi))
  rw [hd, ← add_vec,Nat.add_sub_cancel_left]

theorem product_x (a b : Point) :
    (product a b).x = 2*(multiply (xy a) (xy b)).x/2^49 := by
  simp only [product,asPoint,child,multiply,roundedComponent,xy]
  congr 1
  ring

theorem product_y (a b : Point) :
    (product a b).y = 2*(multiply (xy a) (xy b)).y/2^49 := by
  simp only [product,asPoint,child,multiply,roundedComponent,xy]
  congr 1
  ring

theorem combine_eq {P Q : ℕ → Point}
    (hp : ∀ i < 64, Box (2^49) (xy (P i)))
    (hq : ∀ i < 64, Box (2^49) (xy (Q i)))
    (ho : ∀ i < 64, Box (2^49) (xy (product (P i) (Q i)))) :
    combine (phases P) (phases Q) = phases (fun i => product (P i) (Q i)) := by
  let m (i : ℕ) := multiply (xy (P i)) (xy (Q i))
  have hc := mul_eq (by decide +kernel : 0 < 2^49)
    (by decide +kernel : 16*2^49*2^49 < 2^128) (by decide) (by decide) hp hq
  rw [combine,phases,phases,batchMul_eq (by decide) (by decide) hp hq,hc]
  simp only [phases,packed]
  refine congrArg₂ Pair.mk ?_ ?_
  · exact rescale_eq (f := fun i => (m i).x) (g := fun i => (product (P i) (Q i)).x)
      (fun i hi => ((hp i hi).mul (hq i hi)).1)
      (fun i hi => (ho i hi).1) (fun _ _ => product_x _ _)
  · exact rescale_eq (f := fun i => (m i).y) (g := fun i => (product (P i) (Q i)).y)
      (fun i hi => ((hp i hi).mul (hq i hi)).2)
      (fun i hi => (ho i hi).2) (fun _ _ => product_y _ _)

theorem box_phase {a : ℂ} {p : Point} (ha : ‖a‖ = 1)
    (hp : ‖a - value R48 p‖ ≤ 32 / (R48 : ℝ)) : Box (2^49) (xy p) := by
  have hu := norm_le_norm_sub_add (value R48 p) a
  rw [norm_sub_rev,ha] at hu
  have he : ‖value R48 p‖ ≤ 2 :=
    (hu.trans (add_le_add hp le_rfl)).trans (by norm_num [R48])
  apply box_of_norm
  simp only [value,norm_div,Complex.norm_natCast] at he ⊢
  have hn := (div_le_iff₀ r48_pos).mp he
  norm_num [R48] at hn ⊢
  exact hn

theorem phaseVec_eq {h b r t u : ℕ} {neg : Bool} (hf : Fits h neg r b)
    (ht : t < u+h) (i l : ℕ) :
    phaseVec i l u neg r t = rotVec (rotation i l u neg r) t := by
  have hr : rotVec (rotation i l u neg r) t =
      phases (fun j => rotation i l u neg r t (lo (t+1)+j-1)) := rfl
  rw [hr]
  by_cases he : t < u
  · simp only [phaseVec,he,↓reduceIte,rotation,baseVec]
  have hp (j : ℕ) : Box (2^49) (xy (base i l t j)) :=
    box_phase (Complex.norm_exp_I_mul_ofReal _) (base_close i l u t j)
  have hq (j : ℕ) : Box (2^49) (xy (twist (t+1-u) neg r j)) :=
    box_phase (AddChar.norm_apply _ _) (twist_close (hf.weaken (by omega : t+1-u ≤ h)) j)
  have ho (j : ℕ) := rotBox (i := i) (l := l) hf ht j
  simp only [rotation,if_neg he] at ho
  rw [phaseVec,if_neg he,baseVec,twistVec]
  refine (combine_eq (fun j _ => hp (lo (t+1)+j-1)) (fun j _ => hq (lo (t+1)+j-1))
    (fun j _ => ho (lo (t+1)+j-1))).trans ?_
  simp only [rotation,if_neg he]

end CollatzLocal.Narrow.Trace
end
