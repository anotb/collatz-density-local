module

public import Level.Count.Arc.ArcBank
public import Level.Count.Arc.ArcBook
public import Level.Count.Arc.ArcNatural
public import Level.Count.Comparison.CompactShortMul

/-!
# Short products for the replay

The fast arithmetic is used only under the coordinate bounds proved
for a legal ticket. A single advance returns the same ticket as the
triangular recurrence at the next time.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger Diagonal Column LiftCycle
open Five.Baby (Point origin)

def pushFast (t : ℕ) (old : Buffer) (z : Pair ℕ) : Buffer :=
  let p := batchFast (moveL t old.p) (moveR t old.p) z
  ⟨p,magnitude64Fast p % B^count (t+1)⟩

def feesFast (t m v : ℕ) : ℕ :=
  let x := product64Fast (pushRight t 0 m) v
  3 * copies B 64 + Diagonal.drop 128 64 49 x

def billFast (t m v : ℕ) : ℕ :=
  B^lo (t+1) * (feesFast t m v % B^count (t+1)) +
    B^lost t * ((dropEdge t m + 1)/2)

def stepFast (t : ℕ) (old : Ticket) (z : Pair ℕ) (v : ℕ) : Ticket :=
  ⟨pushFast t old.buf z, old.debt + billFast t old.buf.m v⟩

def blend (p q : Pair ℕ) : Pair ℕ :=
  let c := batchMulFast (2^49) (2^49) p q
  ⟨rescale c.x,rescale c.y⟩

def iterate (T : Bank) (i l u h : ℕ) (neg : Bool) (r : ℕ) (q : Ticket) : Ticket :=
  let t := u+h
  stepFast t q (blend (staticFast i l t) (cyclic (cached T) (h+1) neg r t)) (feeFast l t)

def advanceFrom (i l t : ℕ) (a : Ticket) : ℕ → Ticket
  | 0 => a
  | n+1 => stepFast (t+n) (advanceFrom i l t a n)
      (staticFast i l (t+n)) (feeFast l (t+n))

variable {Z : Row} {t n : ℕ}

theorem pushFast_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n)
    (ha : ∀ i < 64, Box (2^49) (angles Z t i)) :
    pushFast t (frame Z t) (rotVec Z t) = advanceRow t (frame Z t) (rotVec Z t) := by
  have he (i : ℕ) (hi : i < 64) :
      active Z (t+1) i = child (parentL Z t i) (parentR Z t i) (angles Z t i) :=
    slot_step Z t hi
  have hp (i : ℕ) (hi : i < 64) :
      Box (2^51) (child (parentL Z t i) (parentR Z t i) (angles Z t i)) := by
    rw [← he i hi]
    exact states_box hz hn ht _
  have hx : batchFast (moveL t (frame Z t).p) (moveR t (frame Z t).p) (rotVec Z t) =
      batch (moveL t (frame Z t).p) (moveR t (frame Z t).p) (rotVec Z t) := by
    rw [moveL_eq hz hn ht.le,moveR_eq hz hn ht.le,rotVec]
    exact batchFast_eq (fun i _ => parentL_box hz hn ht.le i)
      (fun i _ => parentR_box hz hn ht.le i) ha hp
  simp only [pushFast,advanceRow,hx,magnitude64Fast_eq]

theorem feesFast_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) (l : ℕ) :
    feesFast t (frame Z t).m (variations l t) = localFees t (frame Z t).m (variations l t) := by
  let f (i : ℕ) := (right (A Z) t (lo (t+1)+i)).b
  let g (i : ℕ) := variationUnits l t (lo (t+1)+i-1)
  have ha : ∀ i < 64, f i ≤ 2^54 := fun i _ =>
    (right_cap hz hn ht (lo (t+1)+i)).trans (by decide +kernel)
  have hb : ∀ i < 64, g i ≤ 2^54 := fun i _ =>
    (variation_cap l t (lo (t+1)+i-1)).trans (by decide +kernel)
  have he : product64Fast (pushRight t 0 (frame Z t).m) (variations l t) =
      product64 (pushRight t 0 (frame Z t).m) (variations l t) := by
    rw [pushedRadius hz hn ht,variations]
    exact product64Fast_eq ha hb
  simp only [feesFast,localFees,he]

theorem stepFast_eq (hz : Bound n Z) (hn : n ≤ 294) (ht : t < n) (l : ℕ)
    (ha : ∀ i < 64, Box (2^49) (angles Z t i)) :
    stepFast t (ticket Z l t) (rotVec Z t) (variations l t) = ticket Z l (t+1) := by
  refine Eq.trans ?_ (step_eq hz hn ht l ha)
  simp only [stepFast,step,ticket,billFast,bill,pushFast_eq hz hn ht ha,
    feesFast_eq hz hn ht.le]

theorem blend_eq {P Q : ℕ → Point}
    (hp : ∀ i < 64, Box (2^49) (xy (P i)))
    (hq : ∀ i < 64, Box (2^49) (xy (Q i))) :
    blend (phases P) (phases Q) = combine (phases P) (phases Q) := by
  have he := batchMulFast_eq (by decide : (2:ℕ)^49 ≤ 2^51)
    (by decide : (2:ℕ)^49 ≤ 2^51) hp hq
  simp only [blend,combine,phases,he]

theorem iterate_eq {T : Bank} (ha : BankOk T)
    {k h b r u : ℕ} {neg : Bool} (hf : Fits k neg r b)
    (hu : u ≤ 277) (hk : h < k) (hh : h < 15) (i l : ℕ) :
    iterate T i l u h neg r (ticket (rotation i l u neg r) l (u+h)) =
      ticket (rotation i l u neg r) l (u+(h+1)) := by
  have hp (j : ℕ) : Box (2^49) (xy (base i l (u+h) j)) :=
    box_phase (Complex.norm_exp_I_mul_ofReal _) (base_close i l u (u+h) j)
  have hq (j : ℕ) : Box (2^49) (xy (twist (h+1) neg r j)) :=
    box_phase (AddChar.norm_apply _ _) (twist_close (hf.weaken hk) j)
  have hv := phaseVec_eq hf (by omega : u+h < u+k) i l
  rw [phaseVec,if_neg (by omega : ¬ u+h < u),show u+h+1-u = h+1 by omega] at hv
  have he : blend (baseVec i l (u+h)) (twistVec (h+1) neg r (u+h)) =
      combine (baseVec i l (u+h)) (twistVec (h+1) neg r (u+h)) :=
    blend_eq (P := fun j => base i l (u+h) (lo (u+h+1)+j-1))
      (Q := fun j => twist (h+1) neg r (lo (u+h+1)+j-1))
      (fun _ _ => hp _) (fun _ _ => hq _)
  simp only [iterate,staticFast,feeFast,indexed_eq,precise_eq,staticVec_eq,cached_eq,
    cyclic_eq (ha (h+1) (by omega) hh),staticFee_eq,he,hv]
  exact stepFast_eq (rotation_bound (i := i) (l := l) hf
    (by omega : u+h+1 ≤ u+k)) (by omega) (Nat.lt_succ_self (u+h)) l
    (fun j _ => rotBox hf (by omega : u+h < u+k) _)

theorem advanceFrom_eq {i l : ℕ} {a : Ticket} (ha : a = warm i l t)
    (hl : t+n ≤ 277) : advanceFrom i l t a n = warm i l (t+n) := by
  have hf : Fits 3 false 0 1 := by simp [Fits,signed]
  have hz := rotation_bound (i := i) (l := l) hf (by decide : 277 ≤ 277+3)
  induction n with
  | zero => exact ha
  | succ n ih =>
    have hv := phaseVec_eq hf (by omega : t+n < 277+3) i l
    rw [phaseVec,if_pos (by omega : t+n < 277)] at hv
    rw [advanceFrom,ih (by omega),staticFast,feeFast,indexed_eq,indexed_eq,
      precise_eq,staticVec_eq,staticFee_eq,hv,
      warm_eq hf le_rfl (by omega : t+n ≤ 277),warm_eq hf le_rfl hl]
    exact stepFast_eq hz (by decide) (by omega : t+n < 277) _
      (fun j _ => rotBox hf (by omega : t+n < 277+3) _)

end CollatzLocal.Narrow.Trace
end

/-!
# Kernel interpreter for the binary subdivisions

A zero bit ends the current prefix and requests an exact price check.
A one bit extends the prefix. The first three levels use four initial
addresses. Each subsequent extension checks both children.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger LiftCycle

def approved (x u t : ℕ) (a : Ticket) : Bool :=
  decide (1000 * finalPrice t a x ≤ discount u * (2^50 * 2^28))

def walk (T : Bank) (x i l u : ℕ) (neg : Bool) :
    ℕ → ℕ → ℕ → Ticket → ℕ → Option ℕ
  | 0,_,_,_,_ => none
  | fuel+1,h,r,a,bits =>
    let q := iterate T i l u h neg r a
    if bits%2 = 0 then
      if approved x u (u+(h+1)) q then some (bits/2) else none
    else if h+1 < 3 then
      walk T x i l u neg fuel (h+1) r q (bits/2)
    else
      (walk T x i l u neg fuel (h+1) r q (bits/2)).bind fun rest =>
        walk T x i l u neg fuel (h+1) (r+period (h+1)) q rest

theorem bind_ok {α β : Type} {a : Option α} {f : α → Option β} {y : β}
    (h : a.bind f = some y) : ∃ x, a = some x ∧ f x = some y := by
  cases a with
  | none => contradiction
  | some z => exact ⟨z,rfl,h⟩

variable {T : Bank} {s x i l u h r bits last fuel : ℕ} {neg : Bool} {a : Ticket}

theorem walk_sound (ha : BankOk T) (hu : u ≤ 277) (hs : s ≤ 176) (hp : Price s x)
    (hh : h+fuel ≤ 15) (hq : a = ticket (rotation i l u neg r) l (u+h))
    (hw : walk T x i l u neg fuel h r a bits = some last) :
    Branch s i l u (max 3 (h+1)) neg r := by
  induction fuel generalizing h r a bits last with
  | zero =>
    rw [walk] at hw
    contradiction
  | succ fuel ih =>
    intro b hf
    have he := iterate_eq ha hf hu (by omega : h < max 3 (h+1)) (by omega : h < 15) i l
    rw [walk,hq] at hw
    rw [he] at hw
    split at hw
    · split at hw
      · rename_i hok
        unfold approved at hok
        have hv := of_decide_eq_true hok
        exact Branch.of_ticket hu hs hp (by omega : u+(h+1) ≤ u+max 3 (h+1))
          (by omega) hv b hf
      contradiction
    split at hw
    · rename_i hl
      have hj : Fits (max 3 (h+1+1)) neg r b := by
        rw [show max 3 (h+1+1) = max 3 (h+1) by omega]
        exact hf
      exact ih (by omega : h+1+fuel ≤ 15) rfl hw b hj
    rename_i hl
    obtain ⟨m,hm,hm'⟩ := bind_ok hw
    have hl' : 3 ≤ h+1 := by omega
    rw [max_eq_right hl'] at hf
    rcases hf.children hl' with hc | hc
    · have hj : Fits (max 3 (h+1+1)) neg r b := by
        rw [max_eq_right (by omega : 3 ≤ h+1+1)]
        exact hc
      exact ih (by omega : h+1+fuel ≤ 15) rfl hm b hj
    have hj : Fits (max 3 (h+1+1)) neg (r+period (h+1)) b := by
      rw [max_eq_right (by omega : 3 ≤ h+1+1)]
      exact hc
    exact ih (by omega : h+1+fuel ≤ 15) (prefix_child hl' i l u r neg) hm' b hj

def testCell (T : Bank) (x i l u : ℕ) (a : Ticket) (bits : ℕ) : Option ℕ :=
  if bits%2 = 0 then
    if approved x u u a then some (bits/2) else none
  else
    (walk T x i l u false 15 0 0 a (bits/2)).bind fun b₁ =>
    (walk T x i l u false 15 0 1 a b₁).bind fun b₂ =>
    (walk T x i l u true 15 0 0 a b₂).bind fun b₃ =>
      walk T x i l u true 15 0 1 a b₃

theorem first_address (neg : Bool) (r : ℕ) : ∃ b, Fits 3 neg r b := by
  cases neg with
  | false =>
    refine ⟨3^r,?_⟩
    simp [Fits,signed]
  | true =>
    refine ⟨7*3^r,?_⟩
    rw [Fits,signed,ite_eq_left rfl]
    refine ⟨-(3:ℤ)^r, ?_⟩
    push_cast
    ring

theorem testCell_sound (ha : BankOk T) (hu : u ≤ 277) (hs : s ≤ 176)
    (hp : Price s x) (hq : a = warm i l u)
    (hw : testCell T x i l u a bits = some last) :
    ∀ neg : Bool, ∀ r < period 3, Branch s i l u 3 neg r := by
  have he (neg : Bool) (r : ℕ) :
      a = ticket (rotation i l u neg r) l (u+0) := by
    obtain ⟨b,hb⟩ := first_address neg r
    exact hq.trans (warm_eq hb hu le_rfl i l)
  rw [testCell] at hw
  split at hw
  · split at hw
    · rename_i hok
      intro neg r _
      rw [he neg r] at hok
      unfold approved at hok
      exact Branch.of_ticket hu hs hp (by omega : u+0 ≤ u+3) (by omega)
        (of_decide_eq_true hok)
    contradiction
  obtain ⟨b₁,h₁,hb₁⟩ := bind_ok hw
  obtain ⟨b₂,h₂,hb₂⟩ := bind_ok hb₁
  obtain ⟨b₃,h₃,h₄⟩ := bind_ok hb₂
  intro neg r hr
  have hr' : r = 0 ∨ r = 1 := by change r < 2 at hr; omega
  cases neg <;> rcases hr' with rfl|rfl
  · exact walk_sound ha hu hs hp (by decide : 0+15 ≤ 15) (he false 0) h₁
  · exact walk_sound ha hu hs hp (by decide : 0+15 ≤ 15) (he false 1) h₂
  · exact walk_sound ha hu hs hp (by decide : 0+15 ≤ 15) (he true 0) h₃
  exact walk_sound ha hu hs hp (by decide : 0+15 ≤ 15) (he true 1) h₄

def covered (T : Bank) (x i l u bits : ℕ) : Bool :=
  testCell T x i l u (prepared i l u) bits == some 0

theorem covered_sound {j : ℕ} (ha : BankOk T) (hu : u ≤ 277) (hl : l ≤ 13)
    (hj : (i+1)*2^j ≤ 2^l) (hp : Price (depth u j) x)
    (hc : covered T x i l u bits = true) : Tile i l u := by
  apply Tile.done hl hj
  intro hs
  rw [covered,beq_iff_eq] at hc
  exact testCell_sound ha hu hs hp (prepared_eq i l u) hc

end CollatzLocal.Narrow.Trace
end

/-!
# Combining angular intervals

A bit mask records the skips proved on an interval. Results on the
same interval combine by union. The intersection of the two child
masks holds on their parent. Checking these two rules against the
81 required skips establishes the complete sweep.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger
open Five.Baby (checkTo checkTo_sound)

abbrev Jobs := List (ℕ × ℕ)

def mask : Jobs → ℕ
  | [] => 0
  | (u,_)::xs => 2^u ||| mask xs

def series (i l j : ℕ) : ℕ → Ticket → Jobs → Bool
  | _,_,[] => true
  | t,a,(u,bits)::xs =>
    let p := advanceFrom i l t a (u-t)
    decide (t ≤ u ∧ u ≤ 277 ∧ depth u j ≤ 176) &&
    (testCell bank (quoteAt (depth u j)) i l u p bits == some 0) && series i l j u p xs

def accepted (i l j m : ℕ) (xs : Jobs) : Bool :=
  decide (l ≤ 13 ∧ (i+1)*2^j ≤ 2^l) && (mask xs == m) && series i l j 0 initial xs

def Region (i l m : ℕ) : Prop := ∀ u, m.testBit u = true → Tile i l u

variable {i l j m p q : ℕ} {xs : Jobs}

theorem Region.none (i l : ℕ) : Region i l 0 := by
  intro u hu
  simp at hu

theorem Region.union (ha : Region i l p) (hb : Region i l q)
    (h : p ||| q = m) : Region i l m := by
  intro u hu
  rw [← h,Nat.testBit_or,Bool.or_eq_true] at hu
  exact hu.elim (ha u) (hb u)

theorem Region.up (hl : l < 13)
    (ha : Region (2*i) (l+1) p) (hb : Region (2*i+1) (l+1) q)
    (h : p &&& q = m) : Region i l m := by
  intro u hu
  rw [← h,Nat.testBit_and,Bool.and_eq_true] at hu
  exact Tile.split hl (ha u hu.1) (hb u hu.2)

theorem series_sound {t : ℕ} {a : Ticket} (hl : l ≤ 13) (hj : (i+1)*2^j ≤ 2^l)
    (ha : a = warm i l t) (hx : series i l j t a xs = true) : Region i l (mask xs) := by
  induction xs generalizing t a with
  | nil => exact Region.none i l
  | cons q xs ih =>
    obtain ⟨u,bits⟩ := q
    simp only [series,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hx
    obtain ⟨⟨⟨ht,hu,hd⟩,hc⟩,hs⟩ := hx
    have hp := advanceFrom_eq ha (by omega : t+(u-t) ≤ 277)
    rw [Nat.add_sub_of_le ht] at hp
    intro v hv
    rw [mask,Nat.testBit_or,Bool.or_eq_true] at hv
    by_cases he : u = v
    · subst v
      have hh : 11 ≤ depth u j := le_max_left _ _
      exact Tile.done hl hj (fun _ => testCell_sound bank_ok hu hd (quoteAt_ok hh hd) hp hc)
    rw [Nat.testBit_two_pow_of_ne he] at hv
    exact ih hp hs v (hv.resolve_left (by decide))

theorem accepted_sound (h : accepted i l j m xs = true) : Region i l m := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hl,hj⟩,rfl⟩,hx⟩ := h
  exact series_sound hl hj rfl hx

def fullMask : ℕ := 0x4000200010000800040002000100008040249249249249249249249249ffffffffff

private theorem all_skips :
    checkTo (fun u => decide (0 < discount u → fullMask.testBit u = true)) 278 = true :=
  by decide +kernel

theorem Region.sweep (h : Region 0 1 fullMask) : Sweep := by
  intro u hu hd
  have he := checkTo_sound
    (f := fun v => decide (0 < discount v → fullMask.testBit v = true))
    all_skips (show u < 278 by omega)
  exact h u (of_decide_eq_true he hd)

end CollatzLocal.Narrow.Trace
end
