module

public import Level.Count.Arc.ArcAudit

/-!
# Reading angular and dyadic rows

Every row has 64 slots. The angular factor uses a direct table of
integer rotations. A cyclic shift of two consecutive dyadic blocks
supplies the other factor for every lift, up to conjugation.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open Column Diagonal ArcInteger LiftCycle
open Five.Baby (Point)

def collect (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => collect f n + (f n <<< (128*n))

theorem collect_eq (f : ℕ → ℕ) (n : ℕ) : collect f n = vec B n f := by
  induction n with
  | zero => simp [collect,vec]
  | succ n ih =>
    rw [collect,ih,vec_tail,Nat.shiftLeft_eq,Nat.mul_comm (f n),pow_mul]

def collectPair (P : ℕ → Point) : Pair ℕ :=
  ⟨collect (fun j => code (2^49) (P j).x) 64,
   collect (fun j => code (2^49) (P j).y) 64⟩

theorem collectPair_eq (P : ℕ → Point) : collectPair P = phases P := by
  simp only [collectPair,collect_eq,phases,packed,xy,B]

def staticVec (i l t : ℕ) : Pair ℕ :=
  collectPair fun j => base i l t (lo (t+1)+j-1)

def staticFee (l t : ℕ) : ℕ :=
  collect (fun j => variationUnits l t (lo (t+1)+j-1)) 64

theorem staticVec_eq (i l t : ℕ) : staticVec i l t = baseVec i l t := collectPair_eq _
theorem staticFee_eq (l t : ℕ) : staticFee l t = variations l t := collect_eq _ _

def size (h : ℕ) : ℕ := period (max 3 h)

def ringPoint (h i : ℕ) : Point := table h (i % size h)

def slab (h k : ℕ) : Pair ℕ := collectPair fun i => ringPoint h (64*k+i)

abbrev Bank := ℕ → ℕ → Pair ℕ

def Agrees (T : Bank) (h : ℕ) : Prop :=
  ∀ k < (size h-1)/64+2, T h k = slab h k

def splice (off x y : ℕ) : ℕ :=
  (x + B^64*y) / B^off % B^64

def pairSplice (off : ℕ) (x y : Pair ℕ) : Pair ℕ :=
  ⟨splice off x.x y.x,splice off x.y y.y⟩

def readPair (T : Bank) (h start : ℕ) : Pair ℕ :=
  let r := start % size h
  let k := r / 64
  pairSplice (r%64) (T h k) (T h (k+1))

def front (x : ℕ) : ℕ := x%B+B*(x%B^63)

def fixFirst (t : ℕ) (p : Pair ℕ) : Pair ℕ :=
  if lo (t+1) = 0 then ⟨front p.x,front p.y⟩ else p

def reflectY (p : Pair ℕ) : Pair ℕ := ⟨p.x,2^50 * copies B 64 - p.y⟩

def cyclic (T : Bank) (h : ℕ) (neg : Bool) (r t : ℕ) : Pair ℕ :=
  let p := fixFirst t (readPair T h (r+(lo (t+1)-1)))
  if neg then reflectY p else p

theorem size_pos (h : ℕ) : 0 < size h := by unfold size period; positivity

theorem ring_box (h j : ℕ) : Box (2^49) (xy (ringPoint h j)) := by
  refine box_phase ?_ (table_close _ _)
  rw [entry,turn]
  exact AddChar.norm_apply _ _

theorem splice_eq {p : ℕ} (hp : p < 64) {f : ℕ → ℕ} (hf : Radix B 128 f) :
    splice p (vec B 64 f) (vec B 64 (fun i => f (64+i))) =
      vec B 64 (fun i => f (p+i)) := by
  have hh : Radix B p f := fun i hi => hf i (by omega)
  have ht : Radix B (128-p) (fun i => f (p+i)) := fun i hi => hf _ (by omega)
  rw [splice, ← add_prefix B 64 64 f,show 64+64 = p+(128-p) by omega,
    add_prefix B p,Nat.add_mul_div_left _ _ (by positivity : 0 < B^p),
    Nat.div_eq_of_lt hh.lt,Nat.zero_add,take_eq ht (by omega)]

theorem pairSplice_eq {p : ℕ} (hp : p < 64) {P : ℕ → Point}
    (hP : ∀ i < 128, Box (2^49) (xy (P i))) :
    pairSplice p (phases P) (phases fun i => P (64+i)) =
      phases (fun i => P (p+i)) := by
  have hx : Radix B 128 (fun i => code (2^49) (P i).x) :=
    fun i hi => (code_le (hP i hi).1).trans_lt (by decide +kernel)
  have hy : Radix B 128 (fun i => code (2^49) (P i).y) :=
    fun i hi => (code_le (hP i hi).2).trans_lt (by decide +kernel)
  have ex := splice_eq hp hx
  have ey := splice_eq hp hy
  simp only [B] at ex ey
  simp only [pairSplice,phases,packed,xy,ex,ey]

theorem readPair_eq {T : Bank} {h : ℕ} (ha : Agrees T h) (a : ℕ) :
    readPair T h a = phases (fun i => ringPoint h (a+i)) := by
  let r := a % size h
  let k := r / 64
  have hr : r < size h := Nat.mod_lt _ (size_pos _)
  have hk : k+1 < (size h-1)/64+2 := by unfold k; omega
  have he : readPair T h a =
      pairSplice (r%64) (slab h k) (slab h (k+1)) := by
    unfold readPair
    exact congrArg₂ (pairSplice _) (ha k (by omega)) (ha (k+1) hk)
  let P (i : ℕ) := ringPoint h (64*k+i)
  have hx : slab h k = phases P := collectPair_eq _
  have hy : slab h (k+1) = phases fun i => P (64+i) := by
    rw [slab,collectPair_eq]
    exact congrArg phases (funext fun i => by
      unfold P
      rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc])
  rw [he,hx,hy,pairSplice_eq (Nat.mod_lt _ (by decide)) (fun i _ => ring_box _ _)]
  apply congrArg phases
  funext i
  have hu : 64*k+r%64 = r := Nat.div_add_mod _ _
  unfold ringPoint
  rw [← Nat.add_assoc,hu,show r = a%size h from rfl,Nat.mod_add_mod]

theorem front_eq {f : ℕ → ℕ} (hf : Radix B 64 f) :
    front (vec B 64 f) = vec B 64 (fun i => f (i-1)) := by
  have h₀ : vec B 64 f % B = f 0 := by
    simpa only [atDigit,pow_zero,Nat.div_one] using hf.get (by decide : 0 < 64)
  rw [front,h₀,take_eq hf (by decide : 63 ≤ 64),vec_head B 63]
  simp only [Nat.zero_sub,Nat.add_sub_cancel]

theorem fixFirst_eq (h r t : ℕ) :
    fixFirst t (phases fun i => ringPoint h (r+(lo (t+1)-1)+i)) =
      phases (fun i => ringPoint h (r+(lo (t+1)+i-1))) := by
  rw [fixFirst]
  split
  · next he =>
      let P (i : ℕ) := ringPoint h (r+i)
      have hx : Radix B 64 (fun i => code (2^49) (P i).x) :=
        fun i _ => (code_le (ring_box h (r+i)).1).trans_lt (by decide +kernel)
      have hy : Radix B 64 (fun i => code (2^49) (P i).y) :=
        fun i _ => (code_le (ring_box h (r+i)).2).trans_lt (by decide +kernel)
      have ex := front_eq hx
      have ey := front_eq hy
      simp only [B,P] at ex ey
      simp only [he,Nat.zero_sub,Nat.add_zero,Nat.zero_add,phases,packed,xy,ex,ey]
  exact congrArg phases (funext fun i => by
    rw [show r+(lo (t+1)-1)+i = r+(lo (t+1)+i-1) by omega])

theorem reflectY_eq {P : ℕ → Point} (hp : ∀ i < 64, Box (2^49) (xy (P i))) :
    reflectY (phases P) = phases fun i => flip (P i) := by
  let f (i : ℕ) := code (2^49) (P i).y
  let g (i : ℕ) := code (2^49) (flip (P i)).y
  have he (i : ℕ) (hi : i < 64) : 2^50 = f i + g i := by
    have h := (hp i hi).2
    change |(P i).y| ≤ _ at h
    have hd := abs_le.mp h
    unfold f g code flip
    simp only [Int.ofNat_eq_coe]
    omega
  have hx := vec_congr (b := B) (n := 64) he
  rw [← copies_eq (by decide : 1 < B), ← add_vec] at hx
  have hh : 2^50 * copies B 64 - vec B 64 f = vec B 64 g := by
    rw [hx,Nat.add_sub_cancel_left]
  exact congrArg (Pair.mk (phases P).x) hh

theorem cyclic_eq {T : Bank} {h : ℕ} (ha : Agrees T h) (neg : Bool) (r t : ℕ) :
    cyclic T h neg r t = twistVec h neg r t := by
  simp only [cyclic,readPair_eq ha,fixFirst_eq,twistVec,twist]
  cases neg
  · rfl
  exact reflectY_eq (P := fun i => ringPoint h (r+(lo (t+1)+i-1)))
    (fun i _ => ring_box _ _)

end CollatzLocal.Narrow.Trace
end

/-!
# Reusing a verified prefix

The angular part does not depend on the lift until time u. At time
u+h the second dyadic child changes the exponent by a multiple of every
period already read. Thus both children inherit the same coordinates
and the same cumulative debits.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger LiftCycle Column
open Five.Baby (checkTo checkTo_sound)

def BankOk (T : Bank) : Prop := ∀ h, 1 ≤ h → h ≤ 15 → Agrees T h

def samePair (x y : Pair ℕ) : Bool := x.x == y.x && x.y == y.y

theorem samePair_sound {p q : Pair ℕ} (h : samePair p q = true) : p = q := by
  cases p; cases q
  simp only [samePair,Bool.and_eq_true,beq_iff_eq] at h
  exact congrArg₂ Pair.mk h.1 h.2

def bankCheck (T : Bank) (h : ℕ) : Bool :=
  checkTo (fun k => samePair (T h k) (slab h k)) ((size h-1)/64+2)

theorem bank_sound {T : Bank} {h : ℕ} (hh : bankCheck T h = true) : Agrees T h := by
  intro k hk
  exact samePair_sound (checkTo_sound (f := fun k => samePair (T h k) (slab h k)) hh hk)

theorem states_ext {Z Z' : Row} {n : ℕ} (hz : ∀ t < n, ∀ j, Z t j = Z' t j) :
    ∀ t ≤ n, A Z t = A Z' t := by
  intro t ht
  induction t with
  | zero => funext j; rw [A,A,states,states]
  | succ t ih =>
    funext j
    rw [A,A,states_step,states_step,hz t ht]
    simp only [left,right]
    have he := ih (by omega)
    unfold A at he
    rw [he]

theorem ticket_ext {Z Z' : Row} {n : ℕ} (hz : ∀ t < n, ∀ j, Z t j = Z' t j) (l : ℕ) :
    ticket Z l n = ticket Z' l n := by
  have ha := states_ext hz
  have he : frame Z n = frame Z' n := by
    have hp : active Z n = active Z' n := by
      funext i
      rw [active,active,ha n le_rfl]
    rw [frame,frame,hp,view,view,ha n le_rfl]
  have hd (t : ℕ) (ht : t ≤ n) : debt Z l t = debt Z' l t := by
    induction t with
    | zero => funext j; rw [debt,debt]
    | succ t ih =>
      funext j
      rw [debt,debt,ih (by omega),pay,pay,left,left,right,right,ha t (by omega)]
  rw [ticket,ticket,he,hd n le_rfl]

theorem twist_period {h k : ℕ} (hh : 3 ≤ h) (hk : k ≤ h) (neg : Bool) (r j : ℕ) :
    twist k neg (r+period h) j = twist k neg r j := by
  have hd : period (max 3 k) ∣ period h :=
    pow_dvd_pow 2 (Nat.sub_le_sub_right (max_le hh hk) 2)
  have he : (r+period h+j) % period (max 3 k) = (r+j)%period (max 3 k) := by
    rw [Nat.add_right_comm,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod]
  simp only [twist,he]

theorem prefix_child {h : ℕ} (hh : 3 ≤ h) (i l u r : ℕ) (neg : Bool) :
    ticket (rotation i l u neg r) l (u+h) =
      ticket (rotation i l u neg (r+period h)) l (u+h) := by
  apply ticket_ext
  intro t ht j
  rw [rotation,rotation,twist_period hh (by omega : t+1-u ≤ h)]

def warm (i l : ℕ) : ℕ → Ticket
  | 0 => initial
  | t+1 => step t (warm i l t) (staticVec i l t) (staticFee l t)

theorem warm_eq {h b r u n : ℕ} {neg : Bool} (hf : Fits h neg r b)
    (hu : u ≤ 277) (hn : n ≤ u) (i l : ℕ) :
    warm i l n = ticket (rotation i l u neg r) l n := by
  have hz := rotation_bound (i := i) (l := l) hf (by omega : u ≤ u+h)
  induction n with
  | zero => exact initial_eq _ _
  | succ n ih =>
    have hv : staticVec i l n = rotVec (rotation i l u neg r) n := by
      rw [staticVec_eq,← phaseVec_eq hf (by omega : n < u+h),phaseVec,if_pos (show n < u from hn)]
    rw [warm,ih (by omega),hv,staticFee_eq]
    exact step_eq hz (by omega) hn _ (fun j _ => rotBox hf (by omega : n < u+h) _)

def follow (T : Bank) (i l u h : ℕ) (neg : Bool) (r : ℕ) (q : Ticket) : Ticket :=
  let t := u+h
  step t q (combine (staticVec i l t) (cyclic T (h+1) neg r t)) (staticFee l t)

theorem next_eq {T : Bank} (ha : BankOk T)
    {k h b r u : ℕ} {neg : Bool} (hf : Fits k neg r b)
    (hu : u ≤ 277) (hk : h < k) (hh : h < 15) (i l : ℕ) :
    follow T i l u h neg r (ticket (rotation i l u neg r) l (u+h)) =
      ticket (rotation i l u neg r) l (u+(h+1)) := by
  have hv := phaseVec_eq hf (by omega : u+h < u+k) i l
  rw [phaseVec,if_neg (by omega : ¬ u+h < u),show u+h+1-u = h+1 by omega] at hv
  simp only [follow,staticVec_eq,staticFee_eq,cyclic_eq (ha (h+1) (by omega) hh),hv]
  exact step_eq (rotation_bound (i := i) (l := l) hf
    (by omega : u+h+1 ≤ u+k)) (by omega) (Nat.lt_succ_self (u+h)) l
    (fun j _ => rotBox hf (by omega : u+h < u+k) _)

end CollatzLocal.Narrow.Trace
end
