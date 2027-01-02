module
public import D37RelayCapital
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.River.Wide
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000


open Source (odd_iter)
open Source.Contact.Secondary.Growth (first gap side next up first_identity first_props
  up_props disjoint up_inj first_inj)

/-- A handoff may appear again after a low visit. Only the prefix up to
the first low is needed to separate all the inverse subtrees. -/
structure Root (X T M : ℕ) (roots : Finset ℕ) (x : ℕ) : Prop where
  odd : Odd x
  unit : x%3 ≠ 0
  lo : 2^X ≤ x
  hi : x < 2^T
  low : ∃ n ≤ M+1, collatzAccel^[n] x < 3^23 ∧
    ∀ i, 0 < i → i < n → collatzAccel^[i] x ∉ roots

structure Frame where
  X : ℕ
  T : ℕ
  M : ℕ
  W : ℕ
  roots : Finset ℕ
  hX : 40 ≤ X
  hT : X < T
  hW : 241*(T-X+6) ≤ 100*W
  root : ∀ x ∈ roots, Root X T M roots x

variable {f : Frame} {i j x y z l : ℕ}

def floorSize (f : Frame) := 2^(f.X-2)
def Rank (f : Frame) (i l y : ℕ) := (4^i*floorSize f+2*3^i)*2^l ≤ 3^i*y

theorem floorSize_high (f : Frame) : 3^23 ≤ floorSize f := by
  have h := f.hX
  exact (by decide : (3:ℕ)^23 ≤ 2^38).trans
    (Nat.pow_le_pow_right (by decide) (by omega : 38 ≤ f.X-2))

theorem Rank.seed (hx : 2^f.X ≤ x) : Rank f 0 0 (first x) := by
  have hp : 2 ≤ floorSize f := (by decide : 2 ≤ (3:ℕ)^23).trans (floorSize_high f)
  have hv : 4*floorSize f ≤ x := by
    have h := f.hX
    rwa [floorSize,show 4=(2:ℕ)^2 by decide,← pow_add,show 2+(f.X-2)=f.X by omega]
  simp only [Rank,pow_zero,one_mul,mul_one]
  unfold first
  split <;> omega

theorem Rank.floor (h : Rank f i l y) : floorSize f ≤ y := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(3:ℕ)^i)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 4) i)).trans
    ((Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)).trans h))

theorem Rank.rise (h : Rank f i l y) : Rank f i (next l) (up y) := by
  have hh : 2^(next l) ≤ 2^l*4 := by
    rw [show 4=(2:ℕ)^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (min_le_right _ _)
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right 4 h).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by unfold up;omega)

theorem Rank.take (h : Rank f i l y) (hl : 0<l) (hu : y%3≠0) :
    Rank f (i+1) (side l y) (first y) := by
  have hp : 2^l*2^gap y=2^side l y*4 := by
    unfold gap side
    split
    · rfl
    · rw [← pow_add,show 4=(2:ℕ)^2 from rfl,← pow_add]
      congr 1
      omega
  have hb := Nat.mul_le_mul_right (2^gap y) h
  rw [Nat.mul_assoc,Nat.mul_assoc,hp,Nat.mul_comm y,← first_identity hu] at hb
  have he : 3^i ≤ 3^i*2^(side l y) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [Rank,pow_succ,pow_succ]
  have hn : 3^i ≤ 2*(3^i * 2^(side l y)) := he.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2))
  linarith only [hb,hn]


/-- The rational slope 241/100 is just above 1/log₂(4/3). -/
theorem growth_factor {a b : ℕ} (h : 241*a ≤ 100*b) :
    (3:ℕ)^b * 2^a ≤ 4^b := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _)
    (by decide : (241:ℕ) ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm a]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h)).trans ?_
  rw [Nat.mul_comm b 241,pow_mul,pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide +kernel) b

theorem Rank.limit (h : Rank f i l y) (hy : y < 16*2^f.T) : i < f.W := by
  by_contra! hi
  have H := f.hW.trans (Nat.mul_le_mul_left 100 hi)
  have he : (3:ℕ)^i*(16*2^f.T) ≤ 4^i*floorSize f := by
    have hx := f.hX
    have ht := f.hT
    have e : 16*2^f.T = 2^(f.T-f.X+6)*floorSize f := by
      rw [floorSize,show 16=(2:ℕ)^4 by decide,← pow_add,← pow_add,
        show 4+f.T=f.T-f.X+6+(f.X-2) by omega]
    rw [e,← mul_assoc]
    exact Nat.mul_le_mul_right _ (growth_factor H)
  have hb := he.trans ((Nat.le_add_right _ (2*3^i)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)).trans h))
  exact (not_lt_of_ge hb) (Nat.mul_lt_mul_of_pos_left hy (by positivity))

def Stop (f : Frame) (y : ℕ) : Prop := 2^f.T ≤ y ∧ y%3 ≠ 0
def Take (f : Frame) (l y : ℕ) : Prop := y < 2^f.T ∧ y%3 ≠ 0 ∧ 0<l

/-- Sibling changes only replace a gap, branch steps increase the age. -/
inductive Walk (f : Frame) : ℕ → ℕ → Prop where
  | start {x : ℕ} (h : x ∈ f.roots) : Walk f 0 (first x)
  | rise {l y : ℕ} (w : Walk f l y) (hn : ¬ Stop f y) : Walk f (next l) (up y)
  | branch {l y : ℕ} (w : Walk f l y) (h : Take f l y) : Walk f (side l y) (first y)

theorem Walk.odd (w : Walk f l y) : Odd y := by
  induction w with
  | start h => exact (first_props (f.root _ h).odd (f.root _ h).unit).1
  | rise _ _ ih => exact (up_props ih).1
  | branch _ h ih => exact (first_props ih h.2.1).1

theorem Walk.cap (w : Walk f l y) : l ≤ 13 := by
  induction w with
  | start => decide
  | rise => exact min_le_left _ _
  | branch _ _ ih => unfold side;split <;> omega

theorem first_small (hx : x < 2^f.T) : first x < 4*2^f.T := by
  unfold first
  split <;> omega

theorem Walk.size (w : Walk f l y) : y<16*2^f.T ∧ (y%3=0 → y<4*2^f.T) := by
  induction w with
  | start h =>
    have hv := first_small (f.root _ h).hi
    exact ⟨by omega,fun _ => hv⟩
  | @rise l y _ hn ih =>
    have hu : y<4*2^f.T := by
      by_cases h : y%3=0
      · exact ih.2 h
      have hh : y<2^f.T := lt_of_not_ge fun he => hn ⟨he,h⟩
      omega
    unfold up
    refine ⟨by omega,?_⟩
    intro hh
    have hy : y<2^f.T := lt_of_not_ge fun he => hn ⟨he,by omega⟩
    omega
  | branch _ h _ =>
    have hv := first_small h.1
    exact ⟨by omega,fun _ => hv⟩


/-- The whole prefix to the first handoff stays above the low threshold.
We keep its actual date, including the initial edge. -/
theorem Walk.path (w : Walk f l y) :
    ∃ i, Rank f i l y ∧ collatzAccel^[i+1] y ∈ f.roots ∧
      ∀ j ≤ i, 3^23 ≤ collatzAccel^[j] y := by
  induction w with
  | start h =>
    have r := f.root _ h
    have a := Rank.seed (f:=f) r.lo
    refine ⟨0,a,?_,?_⟩
    · rw [Function.iterate_one,(first_props r.odd r.unit).2.1]
      exact h
    · intro j hj
      rw [show j=0 by omega,Function.iterate_zero_apply]
      exact (floorSize_high _).trans a.floor
  | @rise l y p _ ih =>
    obtain ⟨i,a,b,c⟩ := ih
    have he := (up_props p.odd).2.1
    refine ⟨i,a.rise,?_,?_⟩
    · rw [Function.iterate_succ_apply,he,← Function.iterate_succ_apply]
      exact b
    · intro j hj
      cases j with
      | zero => exact (floorSize_high _).trans a.rise.floor
      | succ j =>
        rw [Function.iterate_succ_apply,he,← Function.iterate_succ_apply]
        exact c _ hj
  | branch p h ih =>
    obtain ⟨i,a,b,c⟩ := ih
    have aa := a.take h.2.2 h.2.1
    have he := (first_props p.odd h.2.1).2.1
    refine ⟨i+1,aa,?_,?_⟩
    · rw [Function.iterate_succ_apply,he]
      exact b
    · intro j hj
      cases j with
      | zero => exact (floorSize_high _).trans aa.floor
      | succ j =>
        rw [Function.iterate_succ_apply,he]
        exact c _ (by omega)

theorem Walk.blocked (w : Walk f l y) : y ∉ f.roots := by
  intro hy
  obtain ⟨i,_,hx,h⟩ := w.path
  obtain ⟨n,_,hlo,avoid⟩ := (f.root _ hy).low
  have hi : i<n := lt_of_not_ge (fun hn => (not_lt_of_ge (h n hn)) hlo)
  have hn : n ≠ i+1 := by
    intro he
    rw [he] at hlo
    have hh := (f.root _ hx).lo
    have hX := f.hX
    exact (not_lt_of_ge ((by decide : (3:ℕ)^23 ≤ 2^40).trans
      ((Nat.pow_le_pow_right (by decide) hX).trans hh))) hlo
  exact avoid (i+1) (by omega) (by omega) hx

theorem Walk.age (w : Walk f l y)
    (small : ∀ z : ℕ, Odd z → z < 3^23 → ∃ i ≤ 2529, collatzAccel^[i] z = 1) :
    ∃ i ≤ 2530+f.M+f.W, collatzAccel^[i] y = 1 := by
  obtain ⟨i,r,hx,_⟩ := w.path
  have hi := r.limit w.size.1
  have a := f.root _ hx
  obtain ⟨n,hn,hlo,_⟩ := a.low
  obtain ⟨m,hm,h⟩ := small _ (odd_iter a.odd n) hlo
  exact ⟨m+n+(i+1),by omega,by rw [Function.iterate_add_apply,Function.iterate_add_apply,h]⟩

theorem Walk.unique_of_eq (w : Walk f l y)
    (p : Walk f i z) (he : y=z) : l=i := by
  induction w generalizing i z with
  | start h =>
    cases p with
    | start => rfl
    | rise p _ => exact (disjoint (f.root _ h).odd (f.root _ h).unit p.odd he).elim
    | branch p h' =>
      have hu := first_inj (f.root _ h).odd (f.root _ h).unit p.odd h'.2.1 he
      exact (p.blocked (hu ▸ h)).elim
  | rise r _ ih =>
    cases p with
    | start h => exact (disjoint (f.root _ h).odd (f.root _ h).unit r.odd he.symm).elim
    | rise p _ => exact congrArg next (ih p (up_inj he))
    | branch p h => exact (disjoint p.odd h.2.1 r.odd he.symm).elim
  | branch r h ih =>
    cases p with
    | start h' =>
      have hu := first_inj r.odd h.2.1 (f.root _ h').odd (f.root _ h').unit he
      exact (r.blocked (hu.symm ▸ h')).elim
    | rise p _ => exact (disjoint r.odd h.2.1 p.odd he).elim
    | branch p h' =>
      have hu := first_inj r.odd h.2.1 p.odd h'.2.1 he
      exact congrArg₂ side (ih p hu) hu

def label (f : Frame) (y : ℕ) :=
  if h : ∃ i, Walk f i y then Classical.choose h else 0

theorem Walk.label_eq (w : Walk f l y) : label f y=l := by
  rw [label,dite_eq_left (show ∃ i, Walk f i y from ⟨l,w⟩)]
  exact w.unique_of_eq (Classical.choose_spec (show ∃ i, Walk f i y from ⟨l,w⟩)) rfl
    |>.symm

def tree (f : Frame) := (range (16*2^f.T)).filter fun y => Walk f (label f y) y
def leaves (f : Frame) := (tree f).filter (Stop f)
def live (f : Frame) := (tree f).filter fun y => ¬Stop f y
def branch (f : Frame) := (live f).filter fun y => Take f (label f y) y

theorem mem_tree (hy : y∈tree f) : Walk f (label f y) y := (mem_filter.mp hy).2

theorem Walk.mem (w : Walk f l y) : y∈tree f :=
  mem_filter.mpr ⟨mem_range.mpr w.size.1,by rw [w.label_eq];exact w⟩

theorem live_walk (hy : y∈live f) : Walk f (label f y) y := mem_tree (mem_filter.mp hy).1

theorem branch_walk (hy : y∈branch f) : Walk f (label f y) y :=
  live_walk (mem_filter.mp hy).1


#print axioms Walk.unique_of_eq
#print axioms Walk.age

end
end CollatzLocal.Narrow.DensityRoute.Port.River.Wide
end
