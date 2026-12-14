module

public import Level.Count.Delay.DelayedTheory
public import Level.Count.Arc.ArcNatural
public import Level.Count.Comparison.CompactShortMul
public import Level.Count.Delay.DelayedShortRow
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Packed updates of the moving angular window

The two endpoint rows advance independently. Their present sizes and
their separation control the rounding and interpolation charge. The
same quadratic and linear multipliers serve every interval of a fixed
width.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window
open Diagonal Column
open Trace (lo pushLeft pushRight moveL moveR collect indexed)
open Short (D)

abbrev PairRow := Column.Pair ℕ

structure Tape where
  left : PairRow
  right : PairRow
  error : ℕ

def rim (t j : ℕ) : ℕ :=
  if j ≤ t then D * (t.factorial / (j.factorial * (t-j).factorial)) / 2^t + 1 else 0

theorem rim_eq (t j : ℕ) : rim t j = edge t j := by
  rw [rim,edge]
  split
  · rw [Nat.choose_eq_factorial_div_factorial (by assumption)]
  rfl

def startPoint : PairRow :=
  let base := 2^51 * copies B 64
  ⟨base + D, base⟩

def initial : Tape := ⟨startPoint,startPoint,0⟩

def phases (i l t : ℕ) : PairRow :=
  Trace.fill fun j => Trace.exactPhase (i * 3^(lo (t + 1) + j-1)) (2^(l + t + 1))

def quadRow (l t : ℕ) : ℕ :=
  collect (fun j => quad (44*3^(lo (t + 1) + j-1)) (7*2^(l + t + 1))) 64

def linearRow (l t : ℕ) : ℕ :=
  collect (fun j => linear (44*3^(lo (t + 1) + j-1)) (7*2^(l + t + 1))) 64

def sizes (x y : PairRow) : ℕ := larger64 (magnitude64Fast x) (magnitude64Fast y)

def separation (x y : PairRow) : ℕ :=
  let b := 2^51 * copies B 64
  magnitude64Fast ⟨b + y.x - x.x,b + y.y - x.y⟩

def smaller (x y : ℕ) : ℕ := x + y-larger64 x y

def nextError (l t a b v w : ℕ) : ℕ :=
  let c := product64Fast (indexed (quadRow l) t) v
  let d := product64Fast (indexed (linearRow l) t) w
  let one := copies B 64
  let z := smaller (2*v) (Diagonal.drop 128 64 48 (c + d) + one)
  Diagonal.drop 128 64 1 (a + b + z+Diagonal.drop 128 64 48 (32*v) + 6*one)

def nextPoint (i l t : ℕ) (X : PairRow) : PairRow :=
  batchFast (moveL t X) (moveR t X) (indexed (phases i l) t)

def nextTape (i l t : ℕ) (s : Tape) : Tape :=
  let u := lo t
  let a := pushLeft t (rim t (u + 64)) s.error
  let b := pushRight t (if u = 0 then 0 else rim t (u-1)) s.error
  let v := pushRight t 1 (sizes s.left s.right)
  let w := pushRight t 1 (separation s.left s.right)
  ⟨nextPoint i l t s.left, nextPoint (i + 1) l t s.right, nextError l t a b v w⟩

def advance (i l t : ℕ) (s : Tape) : ℕ → Tape
  | 0 => s
  | d + 1 => nextTape i l (t + d) (advance i l t s d)

def same (s z : Tape) : Bool :=
  s.left.x == z.left.x && s.left.y == z.left.y &&
    s.right.x == z.right.x && s.right.y == z.right.y && s.error == z.error

theorem same_eq {s z : Tape} (h : same s z = true) : s = z := by
  rcases s with ⟨⟨x₁,y₁⟩,⟨x₂,y₂⟩,e⟩
  rcases z with ⟨⟨a,b⟩,⟨c,d⟩,f⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

inductive Seen (i l : ℕ) : ℕ → Tape → Prop
  | first : Seen i l 0 initial
  | more {t : ℕ} {s z : Tape} (d : ℕ) (old : Seen i l t s)
      (ok : same (advance i l t s d) z = true) : Seen i l (t + d) z

end CollatzLocal.Narrow.Delayed.Window
end

/-!
# Interpolation and magnitude estimates in the clipped trace

A deleted entry is bounded directly by its binomial mass. In the
retained interval, the rounded drift bound dominates the exact chord
charge. The estimates also ensure that no coordinate can overflow.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window
open Finset Five Five.Marked CollatzPosDens
open Short (State D val width interp)
open Trace (inside lo)
noncomputable section

variable {s t i j l u : ℕ} {a : ℤ} {p : ℝ} {x : ResidueGroup s}

theorem val_empty : val empty = 0 := by
  simp [Short.val, empty, Column.asPoint, ArcInteger.value, Baby.coord]

private theorem edge_le (hj : j ≤ t) :
    Swap.p t j ≤ (edge t j : ℝ) / D := by
  have he := Short.divide_up (D * t.choose j) (2^t) (by positivity)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  rw [Swap.p, edge, ite_eq_left hj, Nat.cast_add, Nat.cast_one, le_div_iff₀ Short.D_pos]
  exact le_trans (le_of_eq (by ring)) he

private theorem sample_step (hp : Short.Encloses x p t (sample i l t))
    (hl : 0 ≤ p) (hu : p ≤ 1) (hm : Short.Matches x i l p t) :
    Short.Encloses x p (t + 1) (sample i l (t + 1)) := by
  intro j hj
  let a := if j ≤ t then sample i l t j else Short.zero
  let b := if j = 0 then Short.zero else sample i l t (j-1)
  have ha : a.lo = path i l t j ∧ a.hi = path (i + 1) l t j ∧ a.err ≤ loss i l t j := by
    unfold a
    split
    · exact ⟨rfl,rfl,le_rfl⟩
    · rw [path_above (by omega : t < j), path_above (by omega : t < j)]
      exact ⟨rfl,rfl,Nat.zero_le _⟩
  have hb : b.lo = back empty (path i l t) j ∧ b.hi = back empty (path (i + 1) l t) j ∧
      b.err = back 0 (loss i l t) j := by
    unfold b back
    split <;> exact ⟨rfl,rfl,rfl⟩
  by_cases keep : inside t j = true
  · have hh := hp.advance hl hu hm j hj
    have h₁ : interp p (sample i l (t + 1) j) = interp p (Short.step i l t j a b) := by
      simp only [interp,sample,path,keep,↓reduceIte,Short.step,ha.1,ha.2.1,hb.1,hb.2.1]
    rw [h₁]
    refine hh.trans ?_
    apply div_le_div_of_nonneg_right _ Short.D_pos.le
    apply Nat.cast_le.mpr
    change Short.debt l t (j-1) a b ≤ loss i l (t + 1) j
    rw [loss, ite_eq_left keep]
    simp only [Short.debt,Short.radius,Short.gap,amount,rise,gap,hb.1,hb.2.1,hb.2.2]
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right ha.2.2 _) (chord_le _ _ _ _ (by positivity))) _) _)
  simp only [sample,interp,width,path,loss,ite_eq_right keep,val_empty,blend,mul_zero,add_zero,
    sub_zero]
  exact (entry_raw _ _ _).trans (edge_le hj)

theorem enclosed (ha : Odd a) (hl : 0 ≤ p) (hu : p ≤ 1)
    (he : (2:ℝ)^u * a / 3^s = (i + p) / 2^l) (ht : t ≤ u) :
    Short.Encloses (-(2^u * (a : ResidueGroup s))) p t (sample i l t) := by
  obtain ⟨b, _, _, hb⟩ := odd_lift s ha
  induction t with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact Short.enclose_initial _ p 0 le_rfl
  | succ t ih =>
    apply sample_step (ih (by omega)) hl hu
    simpa only [pow_zero, Nat.mod_one,zero_mul,add_zero] using
      Short.match_lift hb he (show 0 ≤ 17 by decide) (show t < u + 0 by omega)

private theorem path_norm (i l : ℕ) (ht : t ≤ 162) (j : ℕ) :
    ‖val (path i l t j)‖ ≤ ((D:ℝ) + 36*t) / D := by
  have hd := Short.D_pos
  induction t generalizing j with
  | zero =>
    rw [path]
    split
    · norm_num [Short.val, Column.asPoint, ArcInteger.value, Baby.coord, Short.D,
        ArcInteger.R48]
    rw [val_empty, norm_zero]
    positivity
  | succ t ih =>
    rw [path]
    split
    · let A := path i l t j
      let B := back empty (path i l t) j
      have ha : ‖val A‖ ≤ _ := ih (by omega) j
      have hb : ‖val B‖ ≤ ((D:ℝ) + 36*t) / D := by
        unfold B back
        split
        · rw [val_empty,norm_zero]; positivity
        exact ih (by omega) _
      have hc : ‖val B‖ ≤ ((2*D : ℕ) : ℝ) / D := hb.trans
        (div_le_div_of_nonneg_right (by
          have hv : (t:ℝ) ≤ 162 := by exact_mod_cast (by omega : t ≤ 162)
          norm_num [Short.D,ArcInteger.R48]
          linarith only [hv]) hd.le)
      have hh := Short.rotated A B _ hc i l t (j-1)
      rw [norm_sub_rev] at hh
      have hg := norm_add_le (val A / 2) (circle (Short.rad i l t (j-1)) * val B / 2)
      refine (norm_le_norm_sub_add _ _).trans ((add_le_add hh hg).trans ?_)
      rw [norm_div,norm_div,norm_mul,show ‖circle (Short.rad i l t (j-1))‖ = 1 from
        Complex.norm_exp_I_mul_ofReal _,one_mul,Complex.norm_ofNat]
      norm_num [Short.D,ArcInteger.R48] at ha hb ⊢
      linarith only [ha,hb]
    rw [val_empty,norm_zero]
    positivity

theorem path_box (i l : ℕ) (ht : t ≤ 162) (j : ℕ) :
    Column.Box (2^50) (path i l t j) := by
  let pt := Column.asPoint (path i l t j) 0
  change Column.Box _ (Trace.xy pt)
  apply Trace.box_of_norm
  have hh := path_norm i l ht j
  change ‖ArcInteger.value D pt‖ ≤ _ at hh
  simp only [ArcInteger.value,norm_div,Complex.norm_natCast] at hh ⊢
  have h := (div_le_div_iff_of_pos_right Short.D_pos).mp hh
  have hv : (t:ℝ) ≤ 162 := by exact_mod_cast ht
  norm_num [Short.D,ArcInteger.R48] at h ⊢
  linarith only [h,hv]

end
end CollatzLocal.Narrow.Delayed.Window
end

/-!
# Transport of the packed endpoints

Every retained coefficient has two incoming parents. At most one
parent on each side of the interval needs a separately supplied entry.
The established bounds on both coordinates permit the packed product.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window
open Finset Diagonal Column
open Trace (lo pushLeft pushRight moveL moveR)
open Short (D)

variable {t i l j : ℕ} {f g : ℕ → ℕ}

def strip {A : Type} (t : ℕ) (f : ℕ → A) := fun i => f (lo t + i)

theorem slideL (hf : Radix B 64 (strip t f)) :
    pushLeft t (f (lo t + 64)) (vec B 64 (strip t f)) = vec B 64 (strip (t + 1) f) := by
  rw [pushLeft]
  split
  · rename_i h
    unfold strip
    rw [← h]
  rename_i h
  have hs := (Trace.lo_step t).resolve_left (Ne.symm h)
  rw [Trace.tail_eq (hf 0 (by decide)), vec_tail B 63]
  refine congrArg₂ Nat.add ?_ ?_
  · exact vec_congr fun k _ => by rw [strip,strip,show lo t + (k + 1) = lo (t + 1) + k by omega]
  rw [strip, show lo (t + 1) + 63 = lo t + 64 by omega]

theorem slideR (hf : Radix B 64 (strip t f)) (z : ℕ) :
    pushRight t (back z f (lo t)) (vec B 64 (strip t f)) =
      vec B 64 (strip (t + 1) (back z f)) := by
  rw [pushRight]
  split
  · rename_i h
    rw [Diagonal.take_eq hf (by decide : 63 ≤ 64), vec_head B 63]
    refine congrArg₂ Nat.add (by rw [strip,Nat.add_zero,h]) ?_
    refine congrArg (B * ·) (vec_congr fun k _ => ?_)
    rw [strip,strip,back,ite_eq_right (by omega),show lo (t + 1) + (k + 1)-1 = lo t + k by omega]
  rename_i h
  have hs := (Trace.lo_step t).resolve_left (Ne.symm h)
  exact vec_congr fun k _ => by
    rw [strip,strip,back,ite_eq_right (by omega),show lo (t + 1) + k-1 = lo t + k by omega]

theorem path_half (ht : t ≤ 162) (i l j : ℕ) :
    Box (2^51) (path i l t j) := by
  obtain ⟨a,b⟩ := path_box i l ht j
  exact ⟨a.trans (by decide),b.trans (by decide)⟩

theorem previous_half (ht : t ≤ 162) (i l j : ℕ) :
    Box (2^51) (back empty (path i l t) j) := by
  rw [back]
  split
  · exact ⟨by decide,by decide⟩
  exact path_half ht _ _ _

def points (i l t : ℕ) : PairRow := packed 128 64 (2^51) (strip t (path i l t))

def rays (i l t j : ℕ) : Point := Short.phase i l t (lo (t + 1) + j - 1)

private theorem boundedCode {v : Point → ℤ}
    (hc : ∀ p, Box (2^51) p → |v p| ≤ (2^51 : ℕ)) (ht : t ≤ 162) (i l : ℕ) :
    Radix B 64 (strip t (fun j => code (2^51) (v (path i l t j)))) :=
  fun j _ => (code_le (hc _ (path_half ht _ _ _))).trans_lt (by decide +kernel)

theorem move_left (ht : t ≤ 162) (i l : ℕ) :
    moveL t (points i l t) = packed 128 64 (2^51) (strip (t + 1) (path i l t)) := by
  have hx := slideL (boundedCode (v := fun p => p.x) (fun _ h => h.1) ht i l)
  have hy := slideL (boundedCode (v := fun p => p.y) (fun _ h => h.2) ht i l)
  have he : path i l t (lo t + 64) = empty := path_out (Or.inr le_rfl)
  rw [he] at hx hy
  exact congrArg₂ Pair.mk hx hy

theorem move_right (ht : t ≤ 162) (i l : ℕ) :
    moveR t (points i l t) = packed 128 64 (2^51) (strip (t + 1) (back empty (path i l t))) := by
  have helper {v : Point → ℤ}
      (hc : ∀ p, Box (2^51) p → |v p| ≤ (2^51 : ℕ)) (hv : v empty = 0) :
      pushRight t (2^51) (vec B 64 (strip t (fun j => code (2^51) (v (path i l t j))))) =
      vec B 64 (fun j => code (2^51) (v (strip (t + 1) (back empty (path i l t)) j))) := by
    have he : back (2^51) (fun j => code (2^51) (v (path i l t j))) (lo t) = 2^51 := by
      rw [back]
      split
      · rfl
      rw [path_out (Or.inl (by omega : lo t - 1 < lo t)),hv]
      rfl
    have hx := slideR (boundedCode hc ht i l) (2^51)
    rw [he] at hx
    rw [hx]
    refine vec_congr fun k _ => ?_
    simp only [strip,back]
    split
    · rw [hv]; rfl
    rfl
  exact congrArg₂ Pair.mk (helper (v := fun p => p.x) (fun _ h => h.1) rfl)
    (helper (v := fun p => p.y) (fun _ h => h.2) rfl)

theorem ray_box (i l t j : ℕ) : Box (2^49) (rays i l t j) :=
  Trace.box_phase (Complex.norm_exp_I_mul_ofReal _)
    ((ArcInteger.phasePoint_ok _ _).bound (by positivity))

theorem phases_eq (i l t : ℕ) : phases i l t = packed 128 64 (2^49) (rays i l t) := by
  rw [phases, Trace.fill_eq (fun j => i * 3^(lo (t + 1) + j-1)) (fun _ => 2^(l + t + 1)),
    Trace.collectPair_eq]
  rfl

theorem next_point_eq (ht : t < 162) (i l : ℕ) :
    nextPoint i l t (points i l t) = points i l (t + 1) := by
  rw [nextPoint,move_left ht.le,move_right ht.le,Trace.indexed_eq,phases_eq]
  let f := strip (t + 1) (path i l t)
  let g := strip (t + 1) (back empty (path i l t))
  have hf (j : ℕ) (_ : j < 64) : Box (2^51) (f j) := path_half ht.le _ _ _
  have hg (j : ℕ) (_ : j < 64) : Box (2^51) (g j) := previous_half ht.le _ _ _
  have hz (j : ℕ) (_ : j < 64) := ray_box i l t j
  have he (j : ℕ) (hj : j < 64) :
      child (f j) (g j) (rays i l t j) = path i l (t + 1) (lo (t + 1) + j) := by
    rw [path,ite_eq_left (Trace.kept _ hj)]
    rfl
  have hc (j : ℕ) (hj : j < 64) : Box (2^51) (child (f j) (g j) (rays i l t j)) := by
    rw [he j hj]
    exact path_half ht _ _ _
  rw [batchFast_eq hf hg hz hc,batch_eq hf hg hz hc]
  unfold points packed
  exact congrArg₂ Pair.mk
    (vec_congr fun j hj => congrArg (fun z : Point => code (2^51) z.x) (he j hj))
    (vec_congr fun j hj => congrArg (fun z : Point => code (2^51) z.y) (he j hj))

private theorem offset_diff {n : ℕ} {f g : ℕ → ℤ}
    (hf : ∀ j < n, |f j| ≤ (2^50 : ℕ)) (hg : ∀ j < n, |g j| ≤ (2^50 : ℕ)) :
    2^51 * copies B n + vec B n (fun j => code (2^51) (g j)) -
      vec B n (fun j => code (2^51) (f j)) =
      vec B n (fun j => code (2^51) (g j - f j)) := by
  have he (j : ℕ) (hj : j < n) :
      2^51 + code (2^51) (g j) =
      code (2^51) (f j) + code (2^51) (g j - f j) := by
    have ha := abs_le.mp (hf j hj)
    have hb := abs_le.mp (hg j hj)
    unfold code
    omega
  rw [copies_eq (by decide +kernel : 1 < B),add_vec,vec_congr he,← add_vec,
    Nat.add_sub_cancel_left]

theorem separation_eq (ht : t ≤ 162) (i l : ℕ) :
    separation (points i l t) (points (i + 1) l t) =
      vec B 64 (strip t (fun j => gap (path i l t j) (path (i + 1) l t j))) := by
  let f := strip t (path i l t)
  let g := strip t (path (i + 1) l t)
  let d := fun j => (⟨(g j).x - (f j).x,(g j).y - (f j).y⟩ : Point)
  have hf (j : ℕ) : Box (2^50) (f j) := path_box i l ht _
  have hg (j : ℕ) : Box (2^50) (g j) := path_box (i + 1) l ht _
  have hd (j : ℕ) (_ : j < 64) : Box (2^51) (d j) := by
    obtain ⟨a,b⟩ := hf j
    obtain ⟨c,e⟩ := hg j
    exact ⟨(abs_sub _ _).trans ((add_le_add c a).trans (by decide)),
      (abs_sub _ _).trans ((add_le_add e b).trans (by decide))⟩
  have hx := offset_diff (n := 64) (f := fun j => (f j).x) (g := fun j => (g j).x)
    (fun j _ => (hf j).1) (fun j _ => (hg j).1)
  have hy := offset_diff (n := 64) (f := fun j => (f j).y) (g := fun j => (g j).y)
    (fun j _ => (hf j).2) (fun j _ => (hg j).2)
  rw [separation,magnitude64Fast_eq]
  have hz : (⟨2^51 * copies B 64 + (points (i+1) l t).x - (points i l t).x,
      2^51 * copies B 64 + (points (i+1) l t).y - (points i l t).y⟩ : PairRow) =
      packed 128 64 (2^51) d := congrArg₂ Pair.mk hx hy
  rw [hz,magnitude_eq hd]
  rfl

theorem sizes_eq (ht : t ≤ 162) (i l : ℕ) :
    sizes (points i l t) (points (i + 1) l t) =
      vec B 64 (strip t (fun j => rise (path i l t j) (path (i + 1) l t j))) := by
  have hp (v j : ℕ) (_ : j < 64) : Box (2^51) (strip t (path v l t) j) :=
    path_half ht _ _ _
  have h (v : ℕ) : Radix (2^127) 64 (fun j => Column.length (strip t (path v l t) j)) :=
    fun j hj => (Trace.length_le (hp v j hj)).trans_lt (by decide +kernel)
  rw [sizes,magnitude64Fast_eq,magnitude64Fast_eq,points,points,
    magnitude_eq (hp i),magnitude_eq (hp (i + 1))]
  exact maximum_eq (h i) (h (i + 1))

end CollatzLocal.Narrow.Delayed.Window
end

/-!
# Exact agreement of the packed chord errors

The high bit of a field is reserved for comparisons. All multiplicands
in the chord charge fit in 54 bits, and additions of total errors use
fewer than 68 bits at any time considered here.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window
open Diagonal Column
open Trace (lo pushLeft pushRight)
open Short (D)

variable {i l t j : ℕ}

theorem edge_small (t j : ℕ) : edge t j ≤ 2^49 := by
  have h : D * t.choose j / 2^t ≤ D :=
    (Nat.div_le_div_right (Nat.mul_le_mul_left D (Nat.choose_le_two_pow _ _))).trans
      (Nat.mul_div_cancel _ (by positivity : 0 < 2^t)).le
  rw [edge]
  split
  · exact (Nat.add_le_add_right h 1).trans (by decide)
  exact Nat.zero_le _

theorem rise_small (ht : t ≤ 162) (i l j : ℕ) :
    rise (path i l t j) (path (i + 1) l t j) ≤ 2^52 :=
  max_le (Trace.length_le (path_half ht _ _ _)) (Trace.length_le (path_half ht _ _ _))

theorem gap_small (ht : t ≤ 162) (i l j : ℕ) :
    gap (path i l t j) (path (i + 1) l t j) ≤ 2^52 := by
  apply Trace.length_le
  obtain ⟨a,b⟩ := path_box i l ht j
  obtain ⟨c,d⟩ := path_box (i + 1) l ht j
  exact ⟨(abs_sub _ _).trans ((add_le_add c a).trans (by decide)),
    (abs_sub _ _).trans ((add_le_add d b).trans (by decide))⟩

theorem previous_rise (ht : t ≤ 162) (i l j : ℕ) :
    rise (back empty (path i l t) j) (back empty (path (i + 1) l t) j) ≤ 2^52 := by
  simp only [back]
  split
  · exact (show rise empty empty ≤ 2^52 by decide +kernel)
  exact rise_small ht _ _ _

theorem previous_gap (ht : t ≤ 162) (i l j : ℕ) :
    gap (back empty (path i l t) j) (back empty (path (i + 1) l t) j) ≤ 2^52 := by
  simp only [back]
  split
  · exact (show gap empty empty ≤ 2^52 by decide +kernel)
  exact gap_small ht _ _ _

theorem loss_limit (ht : t ≤ 162) (i l j : ℕ) : loss i l t j ≤ (t + 1)*2^54 := by
  induction t generalizing j with
  | zero => rw [loss]; exact Nat.zero_le _
  | succ t ih =>
    rw [loss]
    split
    · have ha := ih (by omega) j
      have hb : back 0 (loss i l t) j ≤ (t + 1)*2^54 := by
        rw [back]
        split
        · exact Nat.zero_le _
        exact ih (by omega) _
      have hv := previous_rise (t := t) (by omega) i l j
      simp only [amount,roundedChord,D,ArcInteger.R48]
      omega
    exact (edge_small _ _).trans (by omega)

theorem loss_small (ht : t ≤ 162) (i l j : ℕ) : loss i l t j ≤ 2^64 :=
  (loss_limit ht i l j).trans (by omega)

theorem previous_loss (ht : t ≤ 162) (i l j : ℕ) : back 0 (loss i l t) j ≤ 2^64 := by
  rw [back]
  split
  · exact Nat.zero_le _
  exact loss_small ht _ _ _

variable {a b c d v w : ℕ → ℕ}

private theorem product_eq (hf : ∀ j < 64, a j ≤ 2^54) (hg : ∀ j < 64, b j ≤ 2^54) :
    product64Fast (vec B 64 a) (vec B 64 b) = vec B 64 (fun j => a j * b j) := by
  rw [product64Fast_eq hf hg,product64_eq hf hg]
  exact times_eq (by decide) (by decide) (fun j hj => (hg j hj).trans_lt (by decide +kernel))
    (fun j hj k hk => (Nat.mul_le_mul (hf j hj) (hg k hk)).trans_lt (by decide +kernel))

private theorem smaller_eq (hf : Radix (2^127) 64 a) (hg : Radix (2^127) 64 b) :
    smaller (vec B 64 a) (vec B 64 b) = vec B 64 (fun j => min (a j) (b j)) := by
  have he (x y : ℕ) : larger64 x y = maximum 128 64 x y := by rfl
  rw [smaller,he,maximum_eq hf hg,add_vec,sub_vec
    (fun j _ => by change max (a j) (b j) ≤ a j + b j; omega)]
  exact vec_congr fun _ _ => by omega

theorem next_error (l t : ℕ) (ha : ∀ j < 64, a j ≤ 2^64) (hb : ∀ j < 64, b j ≤ 2^64)
    (hv : ∀ j < 64, v j ≤ 2^52) (hw : ∀ j < 64, w j ≤ 2^52) :
    nextError l t (vec B 64 a) (vec B 64 b) (vec B 64 v) (vec B 64 w) =
      vec B 64 (fun j => amount l t (lo (t + 1) + j-1) (a j) (b j) (v j) (w j)) := by
  let x := fun j => 44*3^(lo (t + 1) + j-1)
  let y := 7*2^(l + t + 1)
  let q := fun j => quad (x j) y
  let d := fun j => linear (x j) y
  let f := fun j => q j * v j + d j * w j
  let g := fun j => min (2*v j) (f j / 2^48 + 1)
  have hq (j : ℕ) (_ : j < 64) : q j ≤ 2^54 :=
    (min_le_left (2*D) _).trans (by decide +kernel)
  have hd (j : ℕ) (_ : j < 64) : d j ≤ 2^54 :=
    (min_le_left (D/2) _).trans (by decide +kernel)
  have hp (j : ℕ) (hj : j < 64) : f j ≤ 2^107 :=
    (Nat.add_le_add (Nat.mul_le_mul (hq j hj) (hv j hj))
      (Nat.mul_le_mul (hd j hj) (hw j hj))).trans (by decide +kernel)
  have hr : Radix B 64 f := fun j hj => (hp j hj).trans_lt (by decide +kernel)
  have hs : Radix B 64 (fun j => 32 * v j) :=
    fun j hj => (Nat.mul_le_mul_left 32 (hv j hj)).trans_lt (by decide +kernel)
  have h₁ : Radix (2^127) 64 (fun j => 2 * v j) :=
    fun j hj => (Nat.mul_le_mul_left 2 (hv j hj)).trans_lt (by decide +kernel)
  have h₂ : Radix (2^127) 64 (fun j => f j / 2^48 + 1) := by
    intro j hj
    have hh := hp j hj
    change f j / 2^48 + 1 < 2^127
    omega
  have h₃ : Radix B 64 (fun j => a j + b j + g j + 32*v j / 2^48 + 6) := by
    intro j hj
    have h₄ := ha j hj
    have h₅ := hb j hj
    have h₆ := hv j hj
    simp only [g,B]
    omega
  have hc : product64Fast (Trace.indexed (quadRow l) t) (vec B 64 v) +
      product64Fast (Trace.indexed (linearRow l) t) (vec B 64 w) = vec B 64 f := by
    rw [Trace.indexed_eq,Trace.indexed_eq,quadRow,linearRow,Trace.collect_eq,Trace.collect_eq,
      product_eq hq (fun j hj => (hv j hj).trans (by decide +kernel)),
      product_eq hd (fun j hj => (hw j hj).trans (by decide +kernel)),add_vec]
  have ho : copies B 64 = vec B 64 (fun _ => 1) := by
    simpa only [one_mul] using copies_eq (by decide +kernel : 1 < B) 64 1
  have h₇ : smaller (2 * vec B 64 v) (Diagonal.drop 128 64 48 (vec B 64 f) +
      copies B 64) = vec B 64 g := by
    rw [scale,drop_eq (by decide) (by decide) hr,ho,add_vec,smaller_eq h₁ h₂]
  rw [nextError]
  simp only [hc,h₇]
  rw [scale,drop_eq (by decide) (by decide) hs,copies_eq (by decide +kernel : 1 < B),
    add_vec,add_vec,add_vec,add_vec]
  exact drop_eq (by decide) (by decide) h₃

def totals (i l t : ℕ) : ℕ := vec B 64 (strip t (loss i l t))

def mainSize (i l t j : ℕ) := rise (path i l t j) (path (i + 1) l t j)
def diffSize (i l t j : ℕ) := gap (path i l t j) (path (i + 1) l t j)

private theorem frontSize {f : ℕ → ℕ} (h : lo t ≠ 0 → f (lo t - 1) = 1) :
    back 1 f (lo t) = 1 := by
  rw [back]
  split
  · rfl
  exact h (by assumption)

theorem size_back (i l t j : ℕ) :
    back 1 (mainSize i l t) j =
    rise (back empty (path i l t) j) (back empty (path (i + 1) l t) j) := by
  simp only [back, mainSize]
  split
  · exact (by decide +kernel : 1 = rise empty empty)
  rfl

theorem gap_back (i l t j : ℕ) :
    back 1 (diffSize i l t) j =
    gap (back empty (path i l t) j) (back empty (path (i + 1) l t) j) := by
  simp only [back, diffSize]
  split
  · exact (by decide +kernel : 1 = gap empty empty)
  rfl

theorem next_total (ht : t < 162) (i l : ℕ) :
    (nextTape i l t ⟨points i l t,points (i + 1) l t,totals i l t⟩).error = totals i l (t + 1) := by
  have hf : Radix B 64 (strip t (loss i l t)) :=
    fun j _ => (loss_small ht.le _ _ _).trans_lt (by decide +kernel)
  have hg : Radix B 64 (strip t (mainSize i l t)) :=
    fun j _ => (rise_small ht.le _ _ _).trans_lt (by decide +kernel)
  have hh : Radix B 64 (strip t (diffSize i l t)) :=
    fun j _ => (gap_small ht.le _ _ _).trans_lt (by decide +kernel)
  have hl : rim t (lo t + 64) = loss i l t (lo t + 64) := by
    rw [rim_eq,loss_out (Or.inr le_rfl)]
  have hr : (if lo t = 0 then 0 else rim t (lo t - 1)) = back 0 (loss i l t) (lo t) := by
    rw [back]
    split
    · rfl
    rw [rim_eq,loss_out (Or.inl (by omega : lo t - 1 < lo t))]
  have hv : back 1 (mainSize i l t) (lo t) = 1 := by
    refine frontSize fun he => ?_
    simp only [mainSize,path_out (Or.inl (by omega : lo t - 1 < lo t))]
    decide +kernel
  have hw : back 1 (diffSize i l t) (lo t) = 1 := by
    refine frontSize fun he => ?_
    simp only [diffSize,path_out (Or.inl (by omega : lo t - 1 < lo t))]
    decide +kernel
  have hsize : pushRight t 1 (sizes (points i l t) (points (i + 1) l t)) =
      vec B 64 (strip (t + 1) (back 1 (mainSize i l t))) := by
    have h := slideR hg 1
    rw [hv] at h
    rw [sizes_eq ht.le]
    exact h
  have hgap : pushRight t 1 (separation (points i l t) (points (i + 1) l t)) =
      vec B 64 (strip (t + 1) (back 1 (diffSize i l t))) := by
    have h := slideR hh 1
    rw [hw] at h
    rw [separation_eq ht.le]
    exact h
  have h₁ (j : ℕ) (_ : j < 64) : strip (t + 1) (back 1 (mainSize i l t)) j ≤ 2^52 := by
    rw [strip,size_back]
    exact previous_rise ht.le _ _ _
  have h₂ (j : ℕ) (_ : j < 64) : strip (t + 1) (back 1 (diffSize i l t)) j ≤ 2^52 := by
    rw [strip,gap_back]
    exact previous_gap ht.le _ _ _
  simp only [nextTape,totals,hsize,hgap,hl,hr,slideL hf,slideR hf]
  rw [next_error (a := strip (t + 1) (loss i l t)) (b := strip (t + 1) (back 0 (loss i l t)))
    l t (fun _ _ => loss_small ht.le _ _ _) (fun _ _ => previous_loss ht.le _ _ _) h₁ h₂]
  refine vec_congr fun j hj => ?_
  simp only [strip,size_back,gap_back,loss,Trace.kept t hj,↓reduceIte]

def tape (i l t : ℕ) : Tape := ⟨points i l t,points (i + 1) l t,totals i l t⟩

theorem next_tape (ht : t < 162) (i l : ℕ) :
    nextTape i l t (tape i l t) = tape i l (t + 1) :=
  by
    have he := next_total ht i l
    simp only [nextTape] at he
    simp only [tape,nextTape,next_point_eq ht,he]

private theorem at_start (i l : ℕ) : points i l 0 = startPoint := by
  have hx : vec B 64 (fun j => code (2^51) (path i l 0 j).x) =
      2^51 * copies B 64 + D := by
    rw [copies_eq (by decide +kernel : 1 < B),vec_head B 63,vec_head B 63]
    have hf : (fun j : ℕ => code (2^51) (path i l 0 (j + 1)).x) = (fun _ => 2^51) := by
      funext j
      rw [path_above (Nat.succ_pos j)]
      rfl
    rw [hf,show code (2^51) (path i l 0 0).x = 2^51 + D by rfl]
    omega
  have hy : vec B 64 (fun j => code (2^51) (path i l 0 j).y) = 2^51 * copies B 64 := by
    rw [copies_eq (by decide +kernel : 1 < B)]
    refine vec_congr fun j _ => ?_
    cases j with
    | zero => rfl
    | succ j => rw [path_above (Nat.succ_pos j)]; rfl
  simp only [points,packed,strip,Trace.lo_zero,Nat.zero_add,startPoint,hx,hy]

theorem tape_initial (i l : ℕ) : initial = tape i l 0 := by
  have hz : totals i l 0 = 0 := by simp [totals,strip,loss,vec]
  simp only [initial,tape,at_start,hz]

theorem advance_eq {d : ℕ} (ht : t + d ≤ 162) (i l : ℕ) :
    advance i l t (tape i l t) d = tape i l (t + d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [advance,ih (by omega),next_tape (by omega)]
    rfl

theorem Seen.exact {s : Tape} (h : Seen i l t s) (ht : t ≤ 162) : s = tape i l t := by
  induction h with
  | first => exact tape_initial _ _
  | more d old ok ih =>
    rw [← same_eq ok, ih (by omega), advance_eq ht]

end CollatzLocal.Narrow.Delayed.Window
end
