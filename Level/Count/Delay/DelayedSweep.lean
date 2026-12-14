module

public import Level.Count.Delay.DelayedEngine
public import Level.Count.Delay.DelayedMode
public import Level.Count.Delay.DelayedEnvelopes
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Comparing two endpoint rows with a common envelope

Only coefficients that can contribute to a count through the current
horizon are read. Entries outside the 64-position prefix window are
charged at the independently known binomial bound.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window
open Finset Column Diagonal
open Trace (lo count)
open Five.Baby (checkTo)
open Short (D)

def factorAbs (i : ℕ) : ℕ := (1 + B) ^ (16 - (i + 1)) * (B - 1) ^ (i + 1)

def fastComponent (i x : ℕ) : ℕ :=
  let k := factorAbs i
  let a := 2 ^ 67 * copies B 80
  let b := 2 ^ 51 * copies B 64
  let z := if (i + 1) % 2 = 0 then a + x*k - b*k else a + b*k - x*k
  Diagonal.drop 128 80 16 z

private theorem factor_sign (i : ℕ) :
    Mode.factor i = if (i + 1) % 2 = 0 then (factorAbs i : ℤ) else -(factorAbs i : ℤ) := by
  rw [Mode.factor,show 1 - (B:ℤ) = -((B - 1 : ℕ) : ℤ) by
    rw [Nat.cast_sub (by decide : 1 ≤ B),Nat.cast_one]; ring]
  split
  · rename_i h
    rw [(Nat.even_iff.mpr h).neg_pow]
    simp only [factorAbs,B,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  · rename_i h
    have ho : Odd (i + 1) := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_pow,mul_neg]
    simp only [factorAbs,B,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

theorem fastComponent_eq (i x : ℕ) :
    fastComponent i x = Mode.component x (Mode.factor i) := by
  let k := factorAbs i
  let a := 2 ^ 67 * copies B 80
  let b := 2 ^ 51 * copies B 64
  have one (p q : ℕ) : a + p*k - q*k =
      ((a:ℤ) + ((p:ℤ) - q) * k).toNat := by
    rw [sub_mul]
    rw [← Nat.cast_mul,← Nat.cast_mul]
    omega
  rw [fastComponent,Mode.component,factor_sign]
  split
  · exact congrArg (Diagonal.drop 128 80 16) (one x b)
  · rw [mul_neg,← neg_mul,neg_sub]
    exact congrArg (Diagonal.drop 128 80 16) (one b x)

def fastMode (X : PairRow) (i : ℕ) : ℕ :=
  (Column.magnitude 80 ⟨fastComponent i X.x, fastComponent i X.y⟩ + 2 * copies B 80) <<< 16

theorem fastMode_eq (X : PairRow) (i : ℕ) : fastMode X i = mode X i := by
  simp only [fastMode,fastComponent_eq,mode]

def trim (n x : ℕ) : ℕ := x &&& ((2 ^ 127 - 1) * copies B n)

def covers (n x y : ℕ) : Bool :=
  let a := trim n x
  let b := trim n y
  a == x % B^n && maximum 128 n a b == b

def above (t y : ℕ) := y >>> (128 * lo t)

def outer (e : Envelope) (t : ℕ) : Bool :=
  checkTo (fun j => if lo t ≤ j ∧ j < lo t + 64 then true
    else decide (rim t j ≤ digit e.err j)) (t + 1)

def fits (e : Envelope) (t : ℕ) (s : Tape) : Bool :=
  covers (count t) (sizes s.left s.right) (above t e.raw) &&
  covers (count t) s.error (above t e.err) &&
  checkTo (fun i => covers (count t + 16) (fastMode s.left i) (above t (e.mode i)) &&
    covers (count t + 16) (fastMode s.right i) (above t (e.mode i))) 16

variable {t i l j n x y : ℕ} {e : Envelope}

theorem digit_at (x j : ℕ) : digit x j = atDigit B x j := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

private theorem trim_digit (x : ℕ) (hj : j < n) :
    digit (trim n x) j = digit x j &&& (2 ^ 127 - 1) := by
  have hb : Radix B n (fun _ => 2 ^ 127 - 1) :=
    fun _ _ => (by decide +kernel : 2 ^ 127 - 1 < B)
  have hm : digit ((2 ^ 127 - 1) * copies B n) j = 2 ^ 127 - 1 := by
    rw [digit_at,copies_eq (by decide +kernel : 1 < B),hb.get hj]
  rw [trim]
  exact (show digit (x &&& ((2 ^ 127 - 1)*copies B n)) j =
      digit x j &&& digit ((2 ^ 127 - 1)*copies B n) j from by
        simp only [digit,Nat.shiftRight_eq_div_pow,Nat.and_div_two_pow,Nat.and_mod_two_pow]).trans
    (congrArg (digit x j &&& ·) hm)

private theorem trim_fields (n x : ℕ) :
    trim n x = vec B n (digit (trim n x)) := by
  have hb : Radix B n (fun _ => 2 ^ 127 - 1) :=
    fun _ _ => (by decide +kernel : 2 ^ 127 - 1 < B)
  have hl : trim n x < B^n :=
    (Nat.and_le_right ..).trans_lt ((copies_eq (by decide +kernel : 1 < B) _ _).trans_lt hb.lt)
  simp only [funext (digit_at (trim n x)),recover (by decide +kernel : 0 < B) hl]

private theorem trim_small (n x : ℕ) : Radix (2 ^ 127) n (digit (trim n x)) := by
  intro j hj
  rw [trim_digit x hj]
  exact (Nat.and_le_right ..).trans_lt (by decide +kernel)

theorem covers_digit (h : covers n x y = true) (hj : j < n) : digit x j ≤ digit y j := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq] at h
  have h₁ : digit (trim n x) j = digit x j := by
    rw [h.1,digit_at,digit_at,atDigit,atDigit,← Nat.mod_mul_right_div_self,
      ← Nat.mod_mul_right_div_self,← pow_succ,Nat.mod_mod_of_dvd _ (pow_dvd_pow B hj)]
  have h₂ : digit (trim n y) j ≤ digit y j := by
    rw [trim_digit y hj]
    exact Nat.and_le_left ..
  let a := digit (trim n x)
  let b := digit (trim n y)
  have he : vec B n (fun i => max (a i) (b i)) = vec B n b := by
    rw [← maximum_eq (trim_small n x) (trim_small n y),← trim_fields,← trim_fields,h.2]
  have hb : Radix B n b := fun i hi => (trim_small n y _ hi).trans (by decide +kernel)
  have hh : Radix B n (fun i => max (a i) (b i)) :=
    fun i hi => max_lt ((trim_small n x _ hi).trans (by decide +kernel)) (hb i hi)
  have ho : max (a j) (b j) = b j := by
    rw [← hh.get hj,he,hb.get hj]
  exact h₁.ge.trans ((max_eq_right_iff.mp ho).trans h₂)

theorem digit_above (t x j : ℕ) : digit (above t x) j = digit x (lo t + j) := by
  simp only [above,digit,Nat.shiftRight_eq_div_pow,Nat.mul_add,pow_add,Nat.div_div_eq_div_mul]

private theorem read_field {f : ℕ → ℕ} (hf : Radix B n f) (hj : j < n) :
    digit (vec B n f) j = f j := (digit_at _ _).trans (hf.get hj)

structure Bounds (e : Envelope) (i l t : ℕ) : Prop where
  outside : outer e t = true
  inside : fits e t (tape i l t) = true

theorem Bounds.raw (h : Bounds e i l t) (ht : t ≤ 162) (hj : j ≤ t) :
    mainSize i l t j ≤ digit e.raw j ∨ path i l t j = empty ∧ path (i + 1) l t j = empty := by
  by_cases hi : lo t ≤ j ∧ j < lo t + 64
  · left
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi.1
    have ha : k < count t := by unfold count; omega
    have hw := h.inside
    simp only [fits,fastMode_eq,Bool.and_eq_true,tape,sizes_eq ht] at hw
    have hu := covers_digit hw.1.1 ha
    have hh : Radix B 64 (strip t (mainSize i l t)) :=
      fun k _ => (rise_small ht i l _).trans_lt (by decide +kernel)
    rw [digit_above] at hu
    exact (read_field hh (by omega : k < 64)).ge.trans hu
  exact Or.inr ⟨path_out (by omega),path_out (by omega)⟩

theorem Bounds.err (h : Bounds e i l t) (ht : t ≤ 162) (hj : j ≤ t) :
    loss i l t j ≤ digit e.err j := by
  by_cases hi : lo t ≤ j ∧ j < lo t + 64
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi.1
    have ha : k < count t := by unfold count; omega
    have hw := h.inside
    simp only [fits,fastMode_eq,Bool.and_eq_true,tape,totals] at hw
    have hu := covers_digit hw.1.2 ha
    have hh : Radix B 64 (strip t (loss i l t)) :=
      fun k _ => (loss_small ht i l _).trans_lt (by decide +kernel)
    rw [digit_above] at hu
    exact (read_field hh (by omega : k < 64)).ge.trans hu
  have hv := h.outside
  rw [outer,ArcInteger.checkTo_iff] at hv
  have he := hv j (by omega)
  rw [ite_eq_right hi,decide_eq_true_eq,rim_eq] at he
  rwa [loss_out (by omega)]

noncomputable section
open CollatzPosDens

def target (i l t j : ℕ) := Short.val (path i l t j)

def combined (i l t : ℕ) (p : ℝ) (j : ℕ) := blend p (target i l t j) (target (i + 1) l t j)

private theorem target_cut (i l t : ℕ) :
    target i l t =
      fun j => if lo t ≤ j ∧ j < lo t + 64 then
        Short.val (strip t (path i l t) (j - lo t)) else 0 := by
  funext j
  split
  · rw [target,strip,Nat.add_sub_of_le (by omega)]
  rw [target,path_out (by omega),val_empty]

theorem target_bound {b : ℕ} (ht : t ≤ 162) (hb : b < 16)
    (h : covers (count t + 16) (mode (points i l t) b) (above t x) = true) (j : ℕ) :
    ‖mixed (target i l t) 16 b j‖ ≤ scaleAt x j := by
  by_cases hj : lo t ≤ j ∧ j ≤ t + 16 ∧ j < lo t + 80
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have hk : k < count t + 16 := by unfold count; omega
    have hp (j : ℕ) (_ : j < 64) : Box (2 ^ 51) (strip t (path i l t) j) :=
      path_half ht i l _
    rw [target_cut]
    refine (mode_bound hp hb (lo t) (lo t + k)).trans ?_
    rw [scaleAt, Mode.digit_shift,scaleAt]
    have hf := covers_digit h hk
    rw [digit_above] at hf
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hf) (by positivity)
  rw [mixed,sum_eq_zero,norm_zero,scaleAt]
  · positivity
  intro a ha
  have he := mem_range.mp ha
  split
  · rw [target]
    rcases lt_or_ge t (j-a) with ht|ht
    · rw [path_above ht, val_empty,zero_mul]
    rw [path_out (by omega),val_empty,zero_mul]
  rfl

theorem Bounds.mode_le {p : ℝ} (h : Bounds e i l t) (ht : t ≤ 162)
    (hp : 0 ≤ p) (hp' : p ≤ 1) {b : ℕ} (hb : b < 16) (j : ℕ) :
    ‖mixed (combined i l t p) 16 b j‖ ≤ scaleAt (e.mode b) j := by
  have he := h.inside
  simp only [fits,fastMode_eq,Bool.and_eq_true,ArcInteger.checkTo_iff,tape] at he
  obtain ⟨hl,hr⟩ := he.2 b hb
  unfold combined
  rw [mixed_blend]
  exact blend_le hp hp' (target_bound ht hb hl j) (target_bound ht hb hr j)

theorem Bounds.enclosed {s : ℕ} {z : ResidueGroup s} {p : ℝ} (h : Bounds e i l t)
    (ht : t ≤ 162) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hc : Short.Encloses z p t (sample i l t)) :
    Enclosed e t z (combined i l t p) where
  zero j hj := by simp [combined,target,path_above hj,val_empty,blend]
  raw j hj := by
    rcases h.raw ht hj with hv | ⟨hu,hw⟩
    · have hs : (Short.radius (sample i l t j) : ℝ) / Short.D ≤ normAt e.raw j := by
        refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) Short.D_pos.le) ?_
        norm_num [normAt,Short.D,ArcInteger.R48]
      exact (blend_le hp hp' (Short.lo_le (sample i l t j))
        (Short.hi_le (sample i l t j))).trans hs
    simp only [combined,target,hu,hw,val_empty,blend,mul_zero,add_zero,norm_zero,normAt]
    positivity
  error j hj := by
    refine (hc j hj).trans ?_
    simp only [Short.width,sample,Short.D,ArcInteger.R48,normAt,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (h.err ht hj)) (by positivity)
  mode _ hb j := h.mode_le ht hp hp' hb j

end
end CollatzLocal.Narrow.Delayed.Window
end

/-!
# Joining the Angular Estimates

Each sector uses the same list of terminal comparisons for every
subinterval in the sector. The histories record the times at which
the required coefficient bounds have been reached. Endpoints are
integers on one common dyadic grid.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window
open Finset Five CollatzPosDens
open scoped Real

abbrev Cuts := List (ℕ × ℕ)

variable {i l q h t r k m n s u d cap : ℕ} {z z' : Tape} {xs : Cuts} {a : ℤ}

def Readings (i l : ℕ) (xs : Cuts) : Prop :=
  ∀ t k, (t,k) ∈ xs → Bounds (box k) i l t

structure Record (i l t : ℕ) (z : Tape) (xs : Cuts) : Prop where
  seen : Seen i l t z
  all : Readings i l xs

theorem Record.start (i l : ℕ) : Record i l 0 initial [] :=
  ⟨Seen.first,fun _ _ h => by cases h⟩

theorem Record.skip (d : ℕ) (b : Record i l t z xs)
    (ok : same (advance i l t z d) z' = true) : Record i l (t + d) z' xs :=
  ⟨Seen.more d b.seen ok,b.all⟩

def bought (z : Tape) (t k : ℕ) : Bool :=
  decide (t ≤ 162) && outer (box k) t && fits (box k) t z

theorem Record.add (k : ℕ) (b : Record i l t z xs) (ok : bought z t k = true) :
    Record i l t z ((t,k)::xs) := by
  simp only [bought,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ht,ho⟩,hf⟩ := ok
  refine ⟨b.seen,?_⟩
  intro v j he
  rw [List.mem_cons,Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩|he
  · exact ⟨ho,by rwa [← b.seen.exact ht]⟩
  exact b.all _ _ he

def PaidTo (q h l cap : ℕ) (xs : Cuts) : Prop :=
  ∀ u, 61 ≤ u → u ≤ cap →
    ∃ t k r, (t,k) ∈ xs ∧ t ≤ 162 ∧ t + r = u ∧ Invoice (box k) q h l t r

theorem PaidTo.start (q h l : ℕ) : PaidTo q h l 60 [] := fun _ _ _ => by omega

theorem PaidTo.add (k m : ℕ) (b : PaidTo q h l n xs) (ht : n + 1 ≤ 162)
    (hi : ∀ r ≤ m, Invoice (box k) q h l (n + 1) r) :
    PaidTo q h l (n + 1 + m) ((n + 1,k)::xs) := by
  intro u hu hv
  by_cases hw : u ≤ n
  · obtain ⟨a,j,r,hmem,ha,he,hf⟩ := b u hu hw
    exact ⟨a,j,r,List.mem_cons_of_mem _ hmem,ha,he,hf⟩
  exact ⟨n + 1,k,u-(n + 1),List.mem_cons_self,ht,by omega,hi _ (by omega)⟩

noncomputable section

def theta (s u : ℕ) (a : ℤ) : ℝ := (2 : ℝ) ^ u * a / 3 ^ s

private theorem angle_le (ha : 0 < a) (hx : theta s u a * 2 ^ l ≤ h) :
    |Marked.angle s u (-a)| ≤ angleCap h l := by
  have hp : 0 ≤ theta s u a := by unfold theta; positivity
  have hc : 0 ≤ 2 * π := by positivity
  rw [Marked.angle,Int.cast_neg,mul_neg,neg_neg,
    show (2 : ℝ) ^ u * a / 3 ^ s = theta s u a by rfl,abs_of_nonneg (mul_nonneg hc hp)]
  calc
    _ ≤ 2 * π * (h / 2 ^ l) := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (by positivity)).mpr hx) hc
    _ ≤ (44/7 : ℝ) * (h / 2 ^ l) := mul_le_mul_of_nonneg_right
      (by linarith only [Real.pi_lt_d6]) (by positivity)
    _ = _ := by rw [angleCap]; ring

private theorem sector_depth (hs : 41 ≤ s) (ha : Odd a) (hp : 0 < a)
    (hq : h * 2 ^ q ≤ 2 ^ l) (hx : theta s u a * 2 ^ l ≤ h) : depth q u ≤ s := by
  have he : (h:ℝ) * 2 ^ q ≤ 2 ^ l := by exact_mod_cast hq
  have hz : theta s u a * 2 ^ q ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < 2 ^ l)).mp
    rw [one_mul,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans he
  rw [theta,div_mul_eq_mul_div,div_le_one (by positivity),mul_right_comm,← pow_add] at hz
  have hb : (2 : ℤ) ^ (u + q) * |a| ≤ 3 ^ s := by
    rw [abs_of_pos hp]
    exact_mod_cast hz
  have ht := Swap.s0_centered (by omega : 15 ≤ s) ha hb
  unfold Swap.s0 at ht
  unfold depth
  omega

def Span (cap lo hi : ℕ) : Prop :=
  ∀ s u (a : ℤ), 41 ≤ s → s ≤ 525 → 61 ≤ u → u ≤ cap → Odd a → 0 < a →
    lo ≤ theta s u a * 2 ^ 15 → theta s u a * 2 ^ 15 ≤ hi →
    ∃ n ≤ delayCut s, ∑ j ∈ range (n + 1), delayCharge (2 ^ u * (a : ResidueGroup s)) n j ≤ 0.999

theorem Span.join {lo mid hi : ℕ} (hf : Span cap lo mid) (hg : Span cap mid hi) :
    Span cap lo hi := by
  intro s u a hs ht hu hv ha hp hl hh
  rcases le_total (theta s u a * 2 ^ 15) (mid : ℝ) with hw|hw
  · exact hf s u a hs ht hu hv ha hp hl hw
  exact hg s u a hs ht hu hv ha hp hw hh

private theorem segment_point {y : ℝ} (hl : l ≤ 15)
    (h₁ : ((i * 2 ^ (15 - l) : ℕ) : ℝ) ≤ y * 2 ^ 15)
    (h₂ : y * 2 ^ 15 ≤ (((i + 1) * 2 ^ (15 - l) : ℕ) : ℝ)) :
    y * 2 ^ l ≤ (i:ℝ) + 1 ∧ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ y = (i + p) / 2 ^ l := by
  have he : y * 2 ^ 15 = y * 2 ^ l * 2 ^ (15 - l) := by
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hl]
  rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₁
  rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at h₂
  have hh : 0 < (2:ℝ) ^ (15 - l) := by positivity
  have hu := (mul_le_mul_iff_left₀ hh).mp h₂
  exact ⟨hu, y * 2 ^ l - i, sub_nonneg.mpr ((mul_le_mul_iff_left₀ hh).mp h₁),
    by linarith only [hu], by rw [add_sub_cancel, mul_div_cancel_right₀ _ (by positivity)]⟩

theorem Readings.span (b : Readings i l xs) (pay : PaidTo q h l cap xs)
    (hl : l ≤ 15) (hq : 1 ≤ q) (hk : h * 2 ^ q ≤ 2 ^ l)
    (hi : i + 1 ≤ h) (hc : cap ≤ 299) :
    Span cap (i * 2 ^ (15 - l)) ((i + 1) * 2 ^ (15 - l)) := by
  intro s u a hs ht hu hv ha hp hlo hhi
  obtain ⟨hz,p,hp₀,hp₁,he⟩ := segment_point hl hlo hhi
  have hh : theta s u a * 2 ^ l ≤ h := hz.trans (by exact_mod_cast hi)
  have hd := sector_depth hs ha hp hk hh
  obtain ⟨t,k,r,htag,ht',rfl,invoice⟩ := pay u hu hv
  have hb := b t k htag
  have he' := enclosed (i := i) (l := l) ha hp₀ hp₁ he (by omega : t ≤ t + r)
  have hz' := hb.enclosed ht' hp₀ hp₁ he'
  refine ⟨t + r + 16,?_,?_⟩
  · unfold depth at hd
    unfold delayCut
    omega
  have hx : -(2 ^ (t + r) * (a : ResidueGroup s)) = 2 ^ (t + r) * ((-a : ℤ) : ResidueGroup s) := by
    rw [Int.cast_neg,mul_neg]
  simpa only [ArcInteger.delayCharge_neg] using
    invoice.close hz' hs ht (by omega) hd hx ha.neg (angle_le hp hh)

end
end CollatzLocal.Narrow.Delayed.Window
end

/-!
# Sparse checkpoints of adjacent angular rows

A segment starts at a certified row. The terminal tape and every
intermediate comparison are checked together. Segments may be split
at any times, including times between successive comparisons.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window

/-- A proposed tape uses 64-bit fields in the source. Restoring the
larger spacing carries no mathematical assumption. Every restored
endpoint is compared with a computed row by the segment check. -/
def spreadStep (d x : ℕ) : ℕ :=
  let width := 64 * d
  let mask := (2^width - 1) * Diagonal.copies (2^(width+width)) (64/d)
  (x ||| (x <<< width)) &&& mask

def restore (x : ℕ) :=
  spreadStep 1 (spreadStep 2 (spreadStep 4 (spreadStep 8 (spreadStep 16 (spreadStep 32 x)))))

def encoded (a b c d e : ℕ) : Tape :=
  ⟨⟨restore a,restore b⟩, ⟨restore c,restore d⟩, restore e⟩

def link (i l finish : ℕ) (target : Tape) : Cuts → ℕ → Tape → Bool
  | [], t, z => decide (t ≤ finish) && same (advance i l t z (finish-t)) target
  | (v,k)::rest, t, z =>
    let next := advance i l t z (v-t)
    decide (t ≤ v) && bought next v k && link i l finish target rest v next

variable {i l t m : ℕ} {z y : Tape} {xs : Cuts}

theorem Record.advanceTo (m : ℕ) (h : Record i l t z xs) (ht : t ≤ m) :
    Record i l m (advance i l t z (m-t)) xs := by
  have hb : same (advance i l t z (m-t)) (advance i l t z (m-t)) = true := by simp [same]
  have he := Record.skip (m-t) h hb
  rwa [Nat.add_sub_of_le ht] at he

theorem Record.extend (cuts : Cuts) (h : Record i l t z xs)
    (ok : link i l m y cuts t z = true) : Record i l m y (cuts.reverse ++ xs) := by
  induction cuts generalizing t z xs with
  | nil =>
    simp only [link,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [List.reverse_nil,List.nil_append]
    have he := h.advanceTo m ok.1
    rwa [same_eq ok.2] at he
  | cons head cuts ih =>
    rcases head with ⟨v,k⟩
    simp only [link,Bool.and_eq_true,decide_eq_true_eq] at ok
    have hu := Record.add k (h.advanceTo v ok.1.1) ok.1.2
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih hu ok.2

end CollatzLocal.Narrow.Delayed.Window
end
