module

public import Level.Count.Estimate.TwinAudit
public import Level.Count.Arc.ArcNatural

/-!
# Midpoint rotations for a 128-column trace

The midpoint of the positive angular interval is (2i + 1) / 2 ^ (l + 1).
Combine its rounded row with a dyadic twist, dividing the signed complex
product by 2 ^ 48 before applying the ordinary child update.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Twin
open Diagonal ArcInteger LiftCycle
open Column (B Pair Box code code_le code_cast packed multiply mul_eq)
open Trace (xy base twist rotation product_x product_y box_phase base_close twist_close rotBox)
open Five.Baby (Point)

def rescale (x : ℕ) : ℕ :=
  Diagonal.drop 128 128 48 x - (2 ^ 53 - 2 ^ 49) * copies B 128

def combine (p q : Pair ℕ) : Pair ℕ :=
  let c := batchMul (2 ^ 49) (2 ^ 49) p q
  ⟨rescale c.x,rescale c.y⟩

def phases (P : ℕ → Point) : Pair ℕ :=
  packed 128 128 (2 ^ 49) (fun i => xy (P i))

def baseVec (i l t : ℕ) : Pair ℕ :=
  phases fun j => base i l t (lo (t + 1) + j - 1)

def twistVec (h : ℕ) (neg : Bool) (r t : ℕ) : Pair ℕ :=
  phases fun j => twist h neg r (lo (t + 1) + j - 1)

def phaseVec (i l u : ℕ) (neg : Bool) (r t : ℕ) : Pair ℕ :=
  if t < u then baseVec i l t
  else combine (baseVec i l t) (twistVec (t + 1 - u) neg r t)

private theorem rescale_code {a b : ℤ} (ha : |a| ≤ (8 * 2 ^ 49 * 2 ^ 49 : ℕ))
    (hb : |b| ≤ (2 ^ 49 : ℕ)) (he : b = (2 * a) / 2 ^ 49) :
    code (8 * 2 ^ 49 * 2 ^ 49) a / 2 ^ 48 = (2 ^ 53 - 2 ^ 49) + code (2 ^ 49) b := by
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_ediv, Nat.cast_add]
  rw [code_cast ha,code_cast hb]
  push_cast
  omega

private theorem rescale_eq {f g : ℕ → ℤ} (hf : ∀ i < 128, |f i| ≤ (8 * 2 ^ 49 * 2 ^ 49 : ℕ))
    (hg : ∀ i < 128, |g i| ≤ (2 ^ 49 : ℕ))
    (he : ∀ i < 128, g i = 2 * f i / 2 ^ 49) :
    rescale (vec B 128 (fun i => code (8 * 2 ^ 49 * 2 ^ 49) (f i))) =
      vec B 128 (fun i => code (2 ^ 49) (g i)) := by
  have hr : Radix B 128 (fun i => code (8 * 2 ^ 49 * 2 ^ 49) (f i)) :=
    fun i hi => (code_le (hf i hi)).trans_lt (by decide +kernel)
  rw [rescale,drop_eq (by decide : 0 < 128) (by decide) hr,
    copies_eq (by decide : 1 < B)]
  have hd := vec_congr (n := 128) (b := B)
    (f := fun i => code (8 * 2 ^ 49 * 2 ^ 49) (f i) / 2 ^ 48)
    (g := fun i => (2 ^ 53 - 2 ^ 49) + code (2 ^ 49) (g i))
    (fun i hi => rescale_code (hf i hi) (hg i hi) (he i hi))
  rw [hd, ← add_vec,Nat.add_sub_cancel_left]

theorem combine_eq {P Q : ℕ → Point}
    (hp : ∀ i < 128, Box (2 ^ 49) (xy (P i)))
    (hq : ∀ i < 128, Box (2 ^ 49) (xy (Q i)))
    (ho : ∀ i < 128, Box (2 ^ 49) (xy (Trace.product (P i) (Q i)))) :
    combine (phases P) (phases Q) = phases (fun i => Trace.product (P i) (Q i)) := by
  let m (i : ℕ) := multiply (xy (P i)) (xy (Q i))
  have hc := mul_eq (by decide +kernel : 0 < 2 ^ 49)
    (by decide +kernel : 16 * 2 ^ 49 * 2 ^ 49 < 2 ^ 128) (by decide) (by decide) hp hq
  rw [combine,phases,phases,batchMul_eq (by decide) (by decide) hp hq,hc]
  simp only [phases,packed]
  refine congrArg₂ Pair.mk ?_ ?_
  · exact rescale_eq (f := fun i => (m i).x) (g := fun i => (Trace.product (P i) (Q i)).x)
      (fun i hi => ((hp i hi).mul (hq i hi)).1)
      (fun i hi => (ho i hi).1) (fun _ _ => product_x _ _)
  · exact rescale_eq (f := fun i => (m i).y) (g := fun i => (Trace.product (P i) (Q i)).y)
      (fun i hi => ((hp i hi).mul (hq i hi)).2)
      (fun i hi => (ho i hi).2) (fun _ _ => product_y _ _)

theorem phaseVec_eq {h b r t u : ℕ} {neg : Bool} (hf : Fits h neg r b)
    (ht : t < u + h) (i l : ℕ) :
    phaseVec i l u neg r t = rotVec (rotation i l u neg r) t := by
  have hr : rotVec (rotation i l u neg r) t =
      phases (fun j => rotation i l u neg r t (lo (t + 1) + j - 1)) := rfl
  rw [hr]
  by_cases he : t < u
  · simp only [phaseVec,he,↓reduceIte,rotation,baseVec]
  have hp (j : ℕ) : Box (2 ^ 49) (xy (base i l t j)) :=
    box_phase (Complex.norm_exp_I_mul_ofReal _) (base_close i l u t j)
  have hq (j : ℕ) : Box (2 ^ 49) (xy (twist (t + 1 - u) neg r j)) :=
    box_phase (AddChar.norm_apply _ _) (twist_close (hf.weaken (by omega : t + 1 - u ≤ h)) j)
  have ho (j : ℕ) := rotBox (i := i) (l := l) hf ht j
  simp only [rotation,ite_eq_right he] at ho
  rw [phaseVec,ite_eq_right he,baseVec,twistVec]
  refine (combine_eq (fun j _ => hp (lo (t + 1) + j - 1)) (fun j _ => hq (lo (t + 1) + j - 1))
    (fun j _ => ho (lo (t + 1) + j - 1))).trans ?_
  simp only [rotation,ite_eq_right he]

end CollatzLocal.Narrow.Twin
end

/-!
# Angular rows and the dyadic bank

The verified bank contains 64-digit slabs. Read at offsets a and a + 64
before shifting the entire row to account for count zero. Above the bank
limit direct modular exponentiation keeps the residues below 2 ^ h.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Twin
open ArcInteger Diagonal
open Column (B Pair Box packed code code_le)
open Trace (Bank BankOk Agrees xy base twist ringPoint ring_box variationUnits)
open Trace (collect collect_eq exactPhase exactPhase_x exactPhase_y indexed indexed_eq)
open Five.Baby (Point)

def fill (p : ℕ → Pair ℕ) : Pair ℕ :=
  ⟨collect (fun j => (p j).x) 128, collect (fun j => (p j).y) 128⟩

theorem fill_eq (p d : ℕ → ℕ) :
    fill (fun i => exactPhase (p i) (d i)) =
      phases (fun i => phasePoint (p i) (d i)) := by
  simp only [fill,collect_eq,exactPhase_x,exactPhase_y,phases,packed,xy,B]

def precise (i l t : ℕ) : Pair ℕ :=
  fill fun j => exactPhase ((2 * i + 1) * 3 ^ (lo (t + 1) + j - 1))
    (2 ^ (l + 1) * 2 ^ (t + 1))

def staticVec (i l t : ℕ) : Pair ℕ := indexed (precise i l) t

def staticFee (l t : ℕ) : ℕ :=
  indexed (fun u => collect (fun j => variationUnits l u (lo (u + 1) + j - 1)) 128) t

theorem staticVec_eq (i l t : ℕ) : staticVec i l t = baseVec i l t := by
  rw [staticVec,indexed_eq,precise,baseVec]
  exact fill_eq (fun j => (2 * i + 1) * 3 ^ (lo (t + 1) + j - 1))
    (fun _ => 2 ^ (l + 1) * 2 ^ (t + 1))

theorem staticFee_eq (l t : ℕ) : staticFee l t = variations l t := by
  simp only [staticFee,indexed_eq,collect_eq,variations]

def join (p q : Pair ℕ) : Pair ℕ :=
  ⟨p.x + B ^ 64 * q.x, p.y + B ^ 64 * q.y⟩

theorem join_eq (P : ℕ → Point) :
    join (Trace.phases P) (Trace.phases (fun i => P (64 + i))) = phases P := by
  exact congrArg₂ Pair.mk
    (add_prefix B 64 64 (fun i => code (2 ^ 49) (P i).x)).symm
    (add_prefix B 64 64 (fun i => code (2 ^ 49) (P i).y)).symm

def readPair (T : Bank) (h a : ℕ) : Pair ℕ :=
  join (Trace.readPair (Trace.cached T) h a) (Trace.readPair (Trace.cached T) h (a + 64))

theorem readPair_eq {T : Bank} {h : ℕ} (ha : Agrees T h) (a : ℕ) :
    readPair T h a = phases (fun i => ringPoint h (a + i)) := by
  rw [readPair,Trace.cached_eq,Trace.readPair_eq ha,Trace.readPair_eq ha]
  simp only [Nat.add_assoc]
  exact join_eq (fun i => ringPoint h (a + i))

def residue (d n : ℕ) : ℕ → ℕ
  | 0 => 1 % d
  | k + 1 =>
    let v := residue d (n / 2) k
    (v * v * 3 ^ (n % 2)) % d

theorem residue_eq {d n k : ℕ} (hn : n < 2 ^ k) : residue d n k = 3 ^ n % d := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [show n = 0 by omega, residue, pow_zero]
  | succ k ih =>
    rw [pow_succ] at hn
    have he : (3 : ℕ) ^ n = 3 ^ (n / 2) * 3 ^ (n / 2) * 3 ^ (n % 2) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hm : 3 ^ (n / 2) % d ≡ 3 ^ (n / 2) [MOD d] := Nat.mod_modEq _ _
    rw [residue,ih (by omega : n / 2 < 2 ^ k),he]
    exact (hm.mul hm).mul_right _

def direct (h a : ℕ) : Pair ℕ :=
  fill fun i => exactPhase (residue (2 ^ h) ((a + i) % Trace.size h) (max 3 h - 2)) (2 ^ h)

theorem direct_eq (h a : ℕ) : direct h a = phases (fun i => ringPoint h (a + i)) := by
  have hr (i : ℕ) : (a + i) % Trace.size h < 2 ^ (max 3 h - 2) :=
    Nat.mod_lt _ (Trace.size_pos h)
  have hx (i : ℕ) : residue (2 ^ h) ((a + i) % Trace.size h) (max 3 h - 2) =
      3 ^ ((a + i) % Trace.size h) % 2 ^ h := residue_eq (hr i)
  simp only [direct,hx]
  exact fill_eq (fun i => 3 ^ ((a + i) % Trace.size h) % 2 ^ h) (fun _ => 2 ^ h)

def dyadic (T : Bank) (h a : ℕ) : Pair ℕ :=
  if h ≤ 15 then readPair T h a else direct h a

theorem dyadic_eq {T : Bank} (ha : BankOk T) {h : ℕ} (hh : 1 ≤ h) (a : ℕ) :
    dyadic T h a = phases (fun i => ringPoint h (a + i)) := by
  rw [dyadic]
  split
  · exact readPair_eq (ha h hh (by assumption)) a
  exact direct_eq h a

def front (x : ℕ) : ℕ := x % B + B * (x % B ^ 127)

def fixFirst (t : ℕ) (p : Pair ℕ) : Pair ℕ :=
  if lo (t + 1) = 0 then ⟨front p.x,front p.y⟩ else p

def reflectY (p : Pair ℕ) : Pair ℕ := ⟨p.x,2 ^ 50 * copies B 128 - p.y⟩

def cyclic (T : Bank) (h : ℕ) (neg : Bool) (r t : ℕ) : Pair ℕ :=
  let p := fixFirst t (dyadic T h (r + (lo (t + 1) - 1)))
  if neg then reflectY p else p

theorem front_eq {f : ℕ → ℕ} (hf : Radix B 128 f) :
    front (vec B 128 f) = vec B 128 (fun i => f (i - 1)) := by
  have h₀ : vec B 128 f % B = f 0 := by
    simpa only [atDigit,pow_zero,Nat.div_one] using hf.get (by decide : 0 < 128)
  rw [front,h₀,take_eq hf (by decide : 127 ≤ 128),vec_head B 127]
  simp only [Nat.zero_sub,Nat.add_sub_cancel]

theorem fixFirst_eq (h r t : ℕ) :
    fixFirst t (phases fun i => ringPoint h (r + (lo (t + 1) - 1) + i)) =
      phases (fun i => ringPoint h (r + (lo (t + 1) + i - 1))) := by
  rw [fixFirst]
  split
  · next he =>
      let P (i : ℕ) := ringPoint h (r + i)
      have hx : Radix B 128 (fun i => code (2 ^ 49) (P i).x) :=
        fun i _ => (code_le (ring_box h (r + i)).1).trans_lt (by decide +kernel)
      have hy : Radix B 128 (fun i => code (2 ^ 49) (P i).y) :=
        fun i _ => (code_le (ring_box h (r + i)).2).trans_lt (by decide +kernel)
      have ex := front_eq hx
      have ey := front_eq hy
      simp only [B,P] at ex ey
      simp only [he,Nat.zero_sub,Nat.add_zero,Nat.zero_add,phases,packed,xy,ex,ey]
  exact congrArg phases (funext fun i => by
    rw [show r + (lo (t + 1) - 1) + i = r + (lo (t + 1) + i - 1) by omega])

theorem reflectY_eq {P : ℕ → Point} (hp : ∀ i < 128, Box (2 ^ 49) (xy (P i))) :
    reflectY (phases P) = phases fun i => Trace.flip (P i) := by
  let f (i : ℕ) := code (2 ^ 49) (P i).y
  let g (i : ℕ) := code (2 ^ 49) (Trace.flip (P i)).y
  have he (i : ℕ) (hi : i < 128) : 2 ^ 50 = f i + g i := by
    have h := (hp i hi).2
    change |(P i).y| ≤ _ at h
    have hd := abs_le.mp h
    unfold f g code Trace.flip
    simp only [Int.ofNat_eq_coe]
    omega
  have hx := vec_congr (b := B) (n := 128) he
  rw [← copies_eq (by decide : 1 < B), ← add_vec] at hx
  have hh : 2 ^ 50 * copies B 128 - vec B 128 f = vec B 128 g := by
    rw [hx,Nat.add_sub_cancel_left]
  exact congrArg (Pair.mk (phases P).x) hh

theorem cyclic_eq {T : Bank} (ha : BankOk T) {h : ℕ} (hh : 1 ≤ h) (neg : Bool) (r t : ℕ) :
    cyclic T h neg r t = twistVec h neg r t := by
  simp only [cyclic,dyadic_eq ha hh,fixFirst_eq,twistVec,twist]
  cases neg
  · rfl
  exact reflectY_eq (P := fun i => ringPoint h (r + (lo (t + 1) + i - 1)))
    (fun i _ => ring_box _ _)

end CollatzLocal.Narrow.Twin
end

/-!
# Extending a verified ticket

Every prefix through time u is independent of the lift. Both children
of a dyadic address share its ticket, including the accumulated charges,
because each twist already read is periodic with the parent period.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Twin
open ArcInteger LiftCycle
open Trace (Bank BankOk states states_step pay rotation rotation_bound twist_period rotBox)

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

theorem prefix_child {h : ℕ} (hh : 3 ≤ h) (i l u r : ℕ) (neg : Bool) :
    ticket (rotation i l u neg r) l (u + h) =
      ticket (rotation i l u neg (r + period h)) l (u + h) := by
  apply ticket_ext
  intro t ht j
  rw [rotation,rotation,twist_period hh (by omega : t + 1 - u ≤ h)]

def warm (i l : ℕ) : ℕ → Ticket
  | 0 => initial
  | t + 1 => step t (warm i l t) (staticVec i l t) (staticFee l t)

theorem warm_eq {h b r u n : ℕ} {neg : Bool} (hf : Fits h neg r b)
    (hu : u ≤ 294) (hn : n ≤ u) (i l : ℕ) :
    warm i l n = ticket (rotation i l u neg r) l n := by
  have hz := rotation_bound (i := i) (l := l) hf (by omega : u ≤ u + h)
  induction n with
  | zero => exact initial_eq _ _
  | succ n ih =>
    have hv : staticVec i l n = rotVec (rotation i l u neg r) n := by
      rw [staticVec_eq,← phaseVec_eq hf (by omega : n < u + h),phaseVec,
        ite_eq_left (show n < u from hn)]
    rw [warm,ih (by omega),hv,staticFee_eq]
    exact step_eq hz (by omega) hn _ (fun j _ => rotBox hf (by omega : n < u + h) _)

def follow (T : Bank) (i l u h : ℕ) (neg : Bool) (r : ℕ) (q : Ticket) : Ticket :=
  let t := u + h
  step t q (combine (staticVec i l t) (cyclic T (h + 1) neg r t)) (staticFee l t)

theorem next_eq {T : Bank} (ha : BankOk T)
    {k h b r u : ℕ} {neg : Bool} (hf : Fits k neg r b)
    (hn : u + h < 294) (hk : h < k) (i l : ℕ) :
    follow T i l u h neg r (ticket (rotation i l u neg r) l (u + h)) =
      ticket (rotation i l u neg r) l (u + (h + 1)) := by
  have hv := phaseVec_eq hf (by omega : u + h < u + k) i l
  rw [phaseVec,ite_eq_right (by omega : ¬ u + h < u),show u + h + 1 - u = h + 1 by omega] at hv
  simp only [follow,staticVec_eq,staticFee_eq,cyclic_eq ha (by omega : 1 ≤ h + 1),hv]
  exact step_eq (rotation_bound (i := i) (l := l) hf
    (by omega : u + h + 1 ≤ u + k)) (by omega) (Nat.lt_succ_self (u + h)) l
    (fun j _ => rotBox hf (by omega : u + h < u + k) _)

def advanceFrom (i l t : ℕ) (a : Ticket) : ℕ → Ticket
  | 0 => a
  | n + 1 => step (t + n) (advanceFrom i l t a n)
      (staticVec i l (t + n)) (staticFee l (t + n))

theorem advanceFrom_eq {i l t n : ℕ} {a : Ticket} (ha : a = warm i l t) :
    advanceFrom i l t a n = warm i l (t + n) := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [advanceFrom,ih,Nat.add_succ,warm]

end CollatzLocal.Narrow.Twin
end
