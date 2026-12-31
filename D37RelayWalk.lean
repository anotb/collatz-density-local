module
public import D37RelayVisit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

namespace Secondary.Growth

def first (x : ℕ) := if x%3=1 then (4*x-1)/3 else (2*x-1)/3
def gap (x : ℕ) := if x%3=1 then 2 else 1
def side (l x : ℕ) := if x%3=1 then l else l-1
def next (l : ℕ) := min 13 (l+2)
def up (x : ℕ) := 4*x+1

variable {i j x y z l m n : ℕ} {θ : ℝ}

theorem first_identity (hx : x%3≠0) : 3*first x+1=2^(gap x)*x := by
  unfold first gap
  split <;> norm_num <;> omega

theorem first_props (ho : Odd x) (hu : x%3≠0) :
    Odd (first x) ∧ collatzAccel (first x)=x ∧ Ray.valuation (first x)≤2 := by
  obtain ⟨hg,he⟩ := Kernel.realize ho (first_identity hu)
  rw [hg]
  exact ⟨(Ray.isOdd _).mp (by rw [hg];unfold gap;split <;> decide),
    he,by unfold gap;split <;> decide⟩

theorem first_small (hx : x<top) : first x < 4*top := by
  have hp : 0<top := Nat.two_pow_pos _
  unfold first
  split <;> omega

theorem up_props (ho : Odd x) :
    Odd (up x) ∧ collatzAccel (up x)=collatzAccel x ∧ 2 < Ray.valuation (up x) := by
  have hg := (Ray.isOdd _).mpr ho
  have hpow : 2^(Ray.valuation x)*collatzAccel x=3*x+1 := two_pow_mul_collatzAccel x
  have hh : 3*up x+1=2^(Ray.valuation x+2)*collatzAccel x := by
    rw [pow_add,mul_right_comm,hpow]
    unfold up
    ring
  obtain ⟨h₁,h₂⟩ := Kernel.realize (odd_collatzAccel x) hh
  exact ⟨(Ray.isOdd _).mp (by omega),h₂,by omega⟩

theorem disjoint (hx : Odd x) (hu : x%3≠0) (hy : Odd y) : first x ≠ up y := by
  intro he
  have h := (first_props hx hu).2.2
  rw [he] at h
  exact (not_lt_of_ge h) (up_props hy).2.2

theorem up_inj : Function.Injective up := by
  intro x y h
  unfold up at h
  omega

theorem first_inj (hx : Odd x) (hu : x%3≠0) (hy : Odd y) (hv : y%3≠0)
    (h : first x=first y) : x=y :=
  (first_props hx hu).2.1.symm.trans ((congrArg collatzAccel h).trans (first_props hy hv).2.1)

/-- The offset two pays for the affine term even when a credit is spent
on a side step of gap one. The index i counts side departures only. -/
def baseSize : ℕ := 2^6261
def Rank (i l y : ℕ) := (4^i*baseSize+2*3^i)*2^l ≤ 3^i*y

theorem Rank.seed (hx : 2^6263 ≤ x) : Rank 0 0 (first x) := by
  have hp : baseSize ≥ 2 := by unfold baseSize;decide +kernel
  have hv : 4*baseSize ≤ x := (by unfold baseSize;decide +kernel : 4*baseSize=2^6263).trans_le hx
  simp only [Rank,pow_zero,one_mul,mul_one]
  unfold first
  split <;> omega

theorem Rank.floor (h : Rank i l y) : baseSize ≤ y := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(3:ℕ)^i)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 4) i)).trans
    ((Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)).trans h))

theorem Rank.rise (h : Rank i l y) : Rank i (next l) (up y) := by
  have hh : 2^(next l) ≤ 2^l*4 := by
    rw [show 4=(2:ℕ)^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (min_le_right _ _)
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right 4 h).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by unfold up;omega)

theorem Rank.take (h : Rank i l y) (hl : 0<l) (hu : y%3≠0) :
    Rank (i+1) (side l y) (first y) := by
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

theorem Rank.limit (h : Rank i l y) (hy : y < 16*top) : i < 19225 := by
  by_contra! hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  have he : (3:ℕ)^19225*(16*top) ≤ 4^19225*baseSize := by
    unfold top baseSize
    decide +kernel
  have hh : (3:ℕ)^(19225+k)*(16*top) ≤ 4^(19225+k)*baseSize := by
    rw [pow_add,pow_add,Nat.mul_right_comm _ _ (16*top),Nat.mul_right_comm _ _ baseSize]
    exact Nat.mul_le_mul he (Nat.pow_le_pow_left (by decide) k)
  have hb := hh.trans ((Nat.le_add_right _ (2*3^(19225+k))).trans
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)).trans h))
  exact (not_lt_of_ge hb) (Nat.mul_lt_mul_of_pos_left hy (by positivity))

def Stop (y : ℕ) : Prop := top≤y ∧ y%3≠0
def Take (l y : ℕ) : Prop := y<top ∧ y%3≠0 ∧ 0<l

/-- Siblings replace the current gap. They leave the accelerated
parent unchanged, so the stopping age only increases at a side edge. -/
inductive Walk (θ : ℝ) : ℕ → ℕ → Prop where
  | start {x : ℕ} (h : Root θ x) : Walk θ 0 (first x)
  | rise {l y : ℕ} (w : Walk θ l y) (hn : ¬ Stop y) : Walk θ (next l) (up y)
  | branch {l y : ℕ} (w : Walk θ l y) (h : Take l y) : Walk θ (side l y) (first y)

theorem Walk.odd (w : Walk θ l y) : Odd y := by
  induction w with
  | start h => exact (first_props h.1.odd h.1.unit).1
  | rise _ _ ih => exact (up_props ih).1
  | branch _ h ih => exact (first_props ih h.2.1).1

theorem Walk.cap (w : Walk θ l y) : l ≤ 13 := by
  induction w with
  | start => decide
  | rise => exact min_le_left _ _
  | branch _ _ ih => unfold side;split <;> omega

theorem Walk.size (w : Walk θ l y) : y<16*top ∧ (y%3=0 → y<4*top) := by
  induction w with
  | start h =>
    have hv := first_small h.2.1.2
    exact ⟨by omega,fun _ => hv⟩
  | @rise l y _ hn ih =>
    have hu : y<4*top := by
      by_cases h : y%3=0
      · exact ih.2 h
      have hh : y<top := lt_of_not_ge fun he => hn ⟨he,h⟩
      omega
    unfold up
    refine ⟨by omega,?_⟩
    intro hh
    have hy : y<top := lt_of_not_ge fun he => hn ⟨he,by omega⟩
    omega
  | branch _ h _ =>
    have hv := first_small h.1
    exact ⟨by omega,fun _ => hv⟩

theorem Walk.rank (w : Walk θ l y) : ∃ i, Rank i l y := by
  induction w with
  | start h => exact ⟨0,Rank.seed h.size⟩
  | rise _ _ ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i,hi.rise⟩
  | branch _ h ih =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i+1,hi.take h.2.2 h.2.1⟩

theorem Walk.high (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) : lowMark θ≤y := by
  obtain ⟨_,h⟩ := w.rank
  exact (lowMark_bounds ht).2.trans
    (by exact_mod_cast ((by unfold baseSize;decide +kernel : 3^23≤baseSize).trans h.floor))

theorem Walk.desc (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) :
    ∃ i n, Rank i l y ∧ 0<n ∧ n≤M+2+i ∧ Desc y n := by
  induction w with
  | @start x h =>
    refine ⟨0,slot θ x+1+1,Rank.seed h.size,by omega,?_,?_⟩
    · have hn := h.1.date
      omega
    · exact (h.1.desc ht).next h.2.1.2 (first_props h.1.odd h.1.unit).2.1
  | rise h _ ih =>
    obtain ⟨i,n,h₁,h₂,h₃,h₄⟩ := ih
    exact ⟨i,n,h₁.rise,h₂,h₃,h₄.sibling h₂ (up_props h.odd).2.1⟩
  | branch h hh ih =>
    obtain ⟨i,n,h₁,h₂,h₃,h₄⟩ := ih
    exact ⟨i+1,n+1,h₁.take hh.2.2 hh.2.1,by omega,by omega,
      h₄.next hh.1 (first_props h.odd hh.2.1).2.1⟩

theorem Walk.terminal (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) (hs : Stop y) : Terminal y := by
  have hr : 16*top ≤ roof := by unfold top roof;decide +kernel
  have hy := w.size.1
  obtain ⟨i,n,hrk,_,hd,he⟩ := w.desc ht
  refine ⟨w.odd,hs.2,hs.1,hy.trans_le hr,n,?_,he⟩
  have hh := hrk.limit hy
  unfold M at hd
  omega

private theorem barred (ht : lowMark θ≤collatzAccel y) (ha : ¬Active θ (collatzAccel y))
    (r : Ready θ n y) : False := by
  cases r with
  | begin _ h _ _ => exact (not_lt_of_ge ht) h
  | edge p hg _ => exact ha (by rw [Active,p.slot_eq];exact ⟨p,hg⟩)

theorem Walk.parent (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) :
    lowMark θ≤collatzAccel y ∧ ¬ Active θ (collatzAccel y) := by
  induction w with
  | start h =>
    rw [(first_props h.1.odd h.1.unit).2.1]
    exact ⟨h.2.1.1,h.inactive⟩
  | rise p _ ih => rw [(up_props p.odd).2.1];exact ih
  | branch p h ih =>
    rw [(first_props p.odd h.2.1).2.1]
    exact ⟨p.high ht,fun ha => barred ih.1 ih.2 ha.1⟩

theorem Walk.blocked (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) (n : ℕ) : ¬ Ready θ n y :=
  barred (w.parent ht).1 (w.parent ht).2

theorem Walk.unique_of_eq (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3)
    (p : Walk θ i z) (he : y=z) : l=i := by
  induction w generalizing i z with
  | start h =>
    cases p with
    | start => rfl
    | rise p _ => exact (disjoint h.1.odd h.1.unit p.odd he).elim
    | branch p h' =>
      have hu := first_inj h.1.odd h.1.unit p.odd h'.2.1 he
      exact (p.blocked ht _ (hu ▸ h.1)).elim
  | rise r _ ih =>
    cases p with
    | start h => exact (disjoint h.1.odd h.1.unit r.odd he.symm).elim
    | rise p _ => exact congrArg next (ih p (up_inj he))
    | branch p h => exact (disjoint p.odd h.2.1 r.odd he.symm).elim
  | branch r h ih =>
    cases p with
    | start h' =>
      have hu := first_inj r.odd h.2.1 h'.1.odd h'.1.unit he
      exact (r.blocked ht _ (hu.symm ▸ h'.1)).elim
    | rise p _ => exact (disjoint r.odd h.2.1 p.odd he).elim
    | branch p h' =>
      have hu := first_inj r.odd h.2.1 p.odd h'.2.1 he
      exact congrArg₂ side (ih p hu) hu

def label (θ : ℝ) (y : ℕ) :=
  if h : ∃ i, Walk θ i y then Classical.choose h else 0

theorem Walk.label_eq (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) : label θ y=l := by
  rw [label,dite_eq_left (show ∃ i, Walk θ i y from ⟨l,w⟩)]
  exact w.unique_of_eq ht (Classical.choose_spec (show ∃ i, Walk θ i y from ⟨l,w⟩)) rfl
    |>.symm

def tree (θ : ℝ) := (range (16*top)).filter fun y => Walk θ (label θ y) y
def leaves (θ : ℝ) := (tree θ).filter Stop
def live (θ : ℝ) := (tree θ).filter fun y => ¬Stop y
def branch (θ : ℝ) := (live θ).filter fun y => Take (label θ y) y

theorem mem_tree (hy : y∈tree θ) : Walk θ (label θ y) y := (mem_filter.mp hy).2

theorem Walk.mem (w : Walk θ l y) (ht : 1≤θ ∧ θ≤3) : y∈tree θ :=
  mem_filter.mpr ⟨mem_range.mpr w.size.1,by rw [w.label_eq ht];exact w⟩

theorem live_walk (hy : y∈live θ) : Walk θ (label θ y) y := mem_tree (mem_filter.mp hy).1

theorem branch_walk (hy : y∈branch θ) : Walk θ (label θ y) y :=
  live_walk (mem_filter.mp hy).1

theorem leaf_separation (ht : 1≤θ ∧ θ≤3) : Disjoint (leaves θ) (direct θ) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  exact (mem_tree (mem_filter.mp hx).1).blocked ht _ (direct_iff.mp hy).1

theorem terminal_set (ht : 1≤θ ∧ θ≤3) : leaves θ ∪ direct θ ⊆ sources := by
  intro x hx
  apply source_iff.mpr
  rcases mem_union.mp hx with h|h
  · exact (mem_tree (mem_filter.mp h).1).terminal ht (mem_filter.mp h).2
  · exact (direct_iff.mp h).terminal ht

#print axioms Walk.unique_of_eq
#print axioms Walk.terminal
#print axioms terminal_set
end Secondary.Growth

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
