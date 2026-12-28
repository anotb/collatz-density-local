module
public import D37RidgePlan20
public import D37OriginTotal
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

namespace Ridge

/-- A source above the threshold knows its first low contact and its
own entire forward prefix below the threshold. -/
def Desc (x n : ℕ) : Prop := collatzAccel^[n] x < 3^23 ∧
  ∀ j : ℕ, 0<j → j≤n → collatzAccel^[j] x < top

def Small : Prop := ∀ z : ℕ, Odd z → z<3^23 → ∃ i ≤ 3658, collatzAccel^[i] z=1

structure Terminal (y : ℕ) : Prop where
  odd : Odd y
  unit : y%3 ≠ 0
  high : top≤y
  roof_lt : y<roof
  done : ∃ n≤131382, Desc y n

def sources := (range roof).filter Terminal

variable {x y m n : ℕ} {θ : ℝ}

theorem source_iff : y ∈ sources ↔ Terminal y :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr h.roof_lt,h⟩⟩

theorem Terminal.clocks (t : Terminal y) (h : Small) :
    (∃ j≤135040, collatzAccel^[j] y = 1) ∧
    ∀ i : ℕ, 0 < i → collatzAccel^[i] y < top := by
  obtain ⟨r,hr,hx,ha⟩ := t.done
  have ho := odd_iter t.odd r
  obtain ⟨n,hn,he⟩ := h _ ho hx
  have low : Low := by
    intro z hz hu
    obtain ⟨j,hj,hj'⟩ := h _ hz hu
    exact ⟨j,by omega,hj'⟩
  constructor
  · exact ⟨n+r,by omega,by rw [Function.iterate_add_apply,he]⟩
  · intro i hi
    rcases le_total i r with h'|h'
    · exact ha i hi h'
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h'
      rw [add_comm,Function.iterate_add_apply]
      exact low_last ho hx low s

theorem Desc.next (h : Desc x n) (hx : x<top) (he : collatzAccel y=x) :
    Desc y (n+1) := by
  refine ⟨by rw [Function.iterate_succ_apply,he];exact h.1,?_⟩
  intro j hj hj'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Function.iterate_succ_apply,he]
  cases j with
  | zero => exact hx
  | succ j => exact h.2 _ (by omega) (by omega)

theorem Desc.sibling (h : Desc x n) (hn : 0<n) (he : collatzAccel y=collatzAccel x) :
    Desc y n := by
  have equal (j : ℕ) (hj : 0<j) : collatzAccel^[j] y=collatzAccel^[j] x := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,he]
  exact ⟨(equal n hn).trans_lt h.1,fun j hj hj' => (equal j hj).trans_lt (h.2 j hj hj')⟩

def Go (θ : ℝ) (m y : ℕ) : Prop :=
  inside θ y ∧ m<M ∧ β m+g*bits y<D

def Link (y : ℕ) : Prop := Odd y ∧ y%3≠0 ∧ Ray.valuation y≤42

/-- m counts the funded moves since the signed low entrance. A ready
site may be immediately absorbed at any one of the three boundaries. -/
inductive Ready (θ : ℝ) : ℕ → ℕ → Prop where
  | begin {y : ℕ} (size : y<2^144) (prior : (collatzAccel y:ℝ)<lowMark θ)
      (o : Odd y) (u : y%3≠0) : Ready θ 0 y
  | edge {m y : ℕ} (prior : Ready θ m (collatzAccel y))
      (inside : Go θ m (collatzAccel y)) (ok : Link y) : Ready θ (m+1) y

theorem Ready.odd (r : Ready θ m y) : Odd y := by
  cases r with
  | begin _ _ h _ => exact h
  | edge _ _ h => exact h.1

theorem Ready.unit (r : Ready θ m y) : y%3 ≠ 0 := by
  cases r with
  | begin _ _ _ h => exact h
  | edge _ _ h => exact h.2.1

theorem Ready.date (r : Ready θ m y) : m≤M := by
  cases r with
  | begin => exact Nat.zero_le _
  | edge _ h _ => exact h.2.1

theorem Ready.unique (r : Ready θ m y) (s : Ready θ n y) : m=n := by
  induction r generalizing n with
  | begin _ hp _ _ =>
    cases s with
    | begin => rfl
    | edge _ h _ => exact ((not_lt_of_ge h.1.1) hp).elim
  | edge _ hg _ ih =>
    cases s with
    | begin _ hp _ _ => exact ((not_lt_of_ge hg.1.1) hp).elim
    | edge p _ _ => exact congrArg Nat.succ (ih p)

def slot (θ : ℝ) (y : ℕ) := if h : ∃ m, Ready θ m y then Classical.choose h else 0

theorem Ready.slot_eq (r : Ready θ m y) : slot θ y=m := by
  rw [slot,dite_eq_left (show ∃ n, Ready θ n y from ⟨m,r⟩)]
  exact (Classical.choose_spec (show ∃ n, Ready θ n y from ⟨m,r⟩)).unique r

theorem Ready.history (r : Ready θ m y) (hl : lowMark θ≤y) : backLow θ (m+1) y := by
  induction r with
  | begin _ hp ho hu =>
    refine ⟨ho,hu,?_,hp⟩
    intro j hj
    have he : j=0 := by omega
    subst j
    exact hl
  | edge _ hg he ih =>
    have hb := ih hg.1.1
    refine ⟨he.1,he.2.1,?_,hb.2.2.2⟩
    intro j hj
    cases j with
    | zero => exact hl
    | succ j => exact hb.2.2.1 j (by omega)

theorem Ready.desc (r : Ready θ m y) (ht : 1≤θ ∧ θ≤3) : Desc y (m+1) := by
  induction r with
  | @begin y _ hp _ _ =>
    have he : Desc (collatzAccel y) 0 := by
      refine ⟨?_,fun _ h h' => by omega⟩
      exact_mod_cast hp.trans_le (lowMark_bounds ht).2
    exact he.next (he.1.trans low_top) rfl
  | edge _ hg _ ih => exact ih.next hg.1.2 rfl

theorem Link.small (h : Link y) (hx : collatzAccel y<top) : y<roof :=
  edge_size (n:=0) ⟨h.1,h.2.1,h.2.2,by intro;omega⟩ hx

theorem Ready.roof_lt (r : Ready θ m y) : y<roof := by
  cases r with
  | begin h _ _ _ =>
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by decide : 144 ≤ 14274))
  | edge _ hg he => exact he.small hg.1.2

theorem Ready.parent (r : Ready θ m y) (ht : 1≤θ ∧ θ≤3) :
    collatzAccel y<top := by
  cases r with
  | @begin y _ hp _ _ =>
    have h : collatzAccel y<3^23 := by exact_mod_cast hp.trans_le (lowMark_bounds ht).2
    exact h.trans low_top
  | edge _ hg _ => exact hg.1.2

def Active (θ : ℝ) (x : ℕ) : Prop := Ready θ (slot θ x) x ∧ Go θ (slot θ x) x

def Root (θ : ℝ) (x : ℕ) : Prop :=
    Ready θ (slot θ x) x ∧ inside θ x ∧ D ≤ β (slot θ x)+g*bits x

def Direct (θ : ℝ) (x : ℕ) : Prop := Ready θ (slot θ x) x ∧ top ≤ x

theorem Root.size (h : Root θ x) : 2^6712 ≤ x := by
  have he := handoff h.1.date h.2.2
  have hz : e (6712:ℕ) ≤ (x:ℝ) :=
    (e_mono (by simpa using he)).trans_eq (e_bits h.1.odd.pos)
  rw [e_nat] at hz
  exact_mod_cast hz

theorem Root.inactive (h : Root θ x) : ¬ Active θ x :=
  fun hx => (not_lt_of_ge h.2.2) hx.2.2.2

theorem Direct.terminal (h : Direct θ x) (ht : 1≤θ ∧ θ≤3) : Terminal x := by
  refine ⟨h.1.odd,h.1.unit,h.2,h.1.roof_lt,slot θ x+1,?_,h.1.desc ht⟩
  have hh := h.1.date
  unfold M at hh
  omega

def roots (θ : ℝ) := (range roof).filter (Root θ)
def direct (θ : ℝ) := (range roof).filter (Direct θ)

theorem root_iff : x∈roots θ ↔ Root θ x :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr h.1.roof_lt,h⟩⟩
theorem direct_iff : x∈direct θ ↔ Direct θ x :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr h.1.roof_lt,h⟩⟩

def dWide : ℝ := 1/10
def reward (y : ℕ) := e (dWide*bits y-D)/y
def ticket (y : ℕ) := e (753+c₀*(bits y-14233))/y

theorem reward_nn (y : ℕ) : 0≤reward y := div_nonneg (e_pos _).le (Nat.cast_nonneg _)
theorem ticket_nn (y : ℕ) : 0≤ticket y := div_nonneg (e_pos _).le (Nat.cast_nonneg _)

theorem ticket_eq (hy : 0<y) :
    ticket y=(2:ℝ)^753*((1:ℝ)/y*((y:ℝ)/(2:ℝ)^14233)^c₀) := by
  have he : (y:ℝ)/(2:ℝ)^14233=e (bits y-14233) := by
    rw [sub_eq_add_neg,e_add,e_neg,e_bits hy,div_eq_mul_inv]
    exact congrArg (fun z => (y:ℝ)*z⁻¹) (e_nat 14233).symm
  rw [ticket,he,e_add,mul_comm c₀]
  have hh : e ((bits y-14233)*c₀) = (e (bits y-14233))^c₀ :=
    Real.rpow_mul (by norm_num) _ _
  have h7 : e 753=(2:ℝ)^753 := e_nat 753
  rw [hh,h7]
  ring

theorem ticket_cap (h : Terminal y) :
    ticket y ≤ (2:ℝ)^755 * 1.04 * (1/(y:ℝ)) := by
  have hh : bits y < 14274 := by exact_mod_cast (bits_lt h.odd.pos h.roof_lt)
  have he : e (753+c₀*(bits y-14233)) ≤ e (755+c₀) :=
    e_mono (by unfold c₀;linarith only [hh])
  rw [e_add 755,show e 755=(2:ℝ)^755 from e_nat 755] at he
  rw [ticket,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (he.trans
    (mul_le_mul_of_nonneg_left (by linarith only [first_bounds.2.1]) (by positivity)))
    (Nat.cast_nonneg _)

theorem direct_paid (h : Direct θ y) (hn : (13130:ℝ) ≤ slot θ y) :
    e (c*bits y - β (slot θ y))/y ≤ ticket y := by
  have hh : bits y < 14274 := by exact_mod_cast (bits_lt h.1.odd.pos h.1.roof_lt)
  have hb := floor (slot θ y)
  unfold κ at hb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply e_mono
  unfold c c₀
  linarith only [hb,hn,hh]

theorem root_paid (h : Root θ y) :
    e (c*bits y - β (slot θ y))/y ≤ reward y := by
  have hh := h.2.2
  unfold g at hh
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply e_mono
  unfold c dWide
  linarith only [hh]

#print axioms Ready.unique
#print axioms Ready.history
#print axioms Root.size
#print axioms Direct.terminal
#print axioms direct_paid
#print axioms root_paid
#print axioms ticket_eq
#print axioms ticket_cap
end Ridge

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
