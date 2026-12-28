module
public import D37MeanTotals
public import D37MeanTicket

/-! Cumulative mass changes within a coarse cell at one fixed multiplier. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

def Edges (v : ℕ → ℕ) : Prop := ∀ c ≤ M, Vertex v c
def unit (v : ℕ → ℕ) (c : ℕ) := ordinate v (c+1)-ordinate v c

def primitive (v : ℕ → ℕ) (b t c : ℕ) :=
  ∑ k ∈ range c, unit v k * atCount b t 37 k

variable {b i j t c : ℕ} {v : ℕ → ℕ}

theorem pos_le (h : Stationary profile) (hi : i ≤ N) (hj : j ≤ N) :
    pos profile i ≤ pos profile j ↔ i ≤ j := by
  refine ⟨fun h' => ?_,fun h' => sorted (x_lt h) h' hj⟩
  by_contra! he
  exact (not_lt.mpr h') ((x_lt h j (he.trans_le hi)).trans_le
    (sorted (x_lt h) (show j+1 ≤ i from he) hi))

theorem mass_le (h : Stationary profile) (hij : i ≤ j) (hj : j ≤ N) :
    mass (profile i) ≤ mass (profile j) := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [mass_step h hj]
    exact (ih (by omega)).trans (Nat.le_add_right ..)

theorem source_eq (h : Stationary profile) (e : Edges v) (hi : i ≤ N) (hc : c≤M)
    (he : pos profile i = y c) : mass (profile i) = ordinate v c := by
  obtain ⟨hk,hx,hm⟩ := e c hc
  have hp : pos profile (key v c) = y c := hx
  have ha := (pos_le h hi hk).mp (he.trans hp.symm).le
  have hb := (pos_le h hk hi).mp (hp.trans he.symm).le
  rw [le_antisymm ha hb,hm]

theorem source_le (h : Stationary profile) (e : Edges v) (hi : i<N) :
    ordinate v (partOf profile i) ≤ mass (profile i) := by
  obtain ⟨hc,hx,_⟩ := inside h hi
  obtain ⟨hk,hk',hm⟩ := e _ hc.le
  rw [←hm]
  exact mass_le h ((pos_le h hk hi.le).mp (le_trans (le_of_eq hk') hx)) hi.le

theorem part_step (h : Stationary profile) (hi : i<N) :
    partOf profile (i+1) = partOf profile i ∨
    (partOf profile (i+1) = partOf profile i+1 ∧
      pos profile (i+1) = y (partOf profile i+1)) := by
  let c := partOf profile i
  let d := partOf profile (i+1)
  have hu : d≤M ∧ y d ≤ pos profile (i+1) ∧ (d<M → pos profile (i+1) < y (d+1)) := by
    rcases lt_or_eq_of_le (show i+1 ≤ N from hi) with h'|h'
    · obtain ⟨ha,hb,hc⟩ := inside h h'
      exact ⟨ha.le,hb,fun _ => (x_lt h _ h').trans_le hc⟩
    have he : d=M := by simp [d,partOf,h']
    rw [he,h',pos,h.stop]
    exact ⟨le_rfl,by decide +kernel,by omega⟩
  obtain ⟨hh,ha,hb⟩ := inside h hi
  have hc : c<M := hh
  have hlow : c≤d := by
    by_contra! hl
    have hz := (hu.2.2 (hl.trans hc)).trans_le (sorted y_lt (show d+1 ≤ c from hl) hc.le)
    exact (not_lt.mpr (ha.trans (x_lt h _ hi).le)) hz
  rcases lt_or_eq_of_le hlow with hs|hs
  swap
  · exact Or.inl hs.symm
  have h₁ := sorted y_lt (show c+1 ≤ d from hs) hu.1
  have h₂ : y d ≤ y (c+1) := hu.2.1.trans hb
  have he : d = c+1 := by
    by_contra! hx
    have hd : c+1<d := by omega
    exact (not_lt.mpr h₂) ((y_lt _ (hd.trans_le hu.1)).trans_le
      (sorted y_lt (show c+1+1 ≤ d from hd) hu.1))
  exact Or.inr ⟨he,le_antisymm hb (h₁.trans hu.2.1)⟩

theorem areas (h : Stationary profile) (e : Edges v) (hi : i≤N) (b t : ℕ) :
    area profile b 37 t i = primitive v b t (partOf profile i) +
      (mass (profile i)-ordinate v (partOf profile i))*atCount b t 37 (partOf profile i) := by
  induction i with
  | zero =>
    have h0 : partOf profile 0=0 := by
      obtain ⟨hc,hx,_⟩ := inside h (show 0<N by decide)
      rw [pos,h.start] at hx
      by_contra! hn
      have he := sorted y_lt (show 1 ≤ partOf profile 0 by omega) hc.le
      exact (by decide +kernel : ¬ y 1 ≤ 0) (he.trans hx)
    rw [h0,area,sum_range_zero,primitive,sum_range_zero,h.left,Nat.zero_sub,Nat.zero_mul,Nat.add_zero]
  | succ i ih =>
    have hn : i<N := hi
    have hd : mass (profile (i+1)) - ordinate v (partOf profile i) =
        mass (profile i) - ordinate v (partOf profile i) +
        (pos profile (i+1)-pos profile i)*ht profile i := by
      have := source_le h e hn
      rw [mass_step h hn]
      omega
    rw [area,sum_range_succ,← area, ih hn.le, scaled,← Nat.mul_assoc, Nat.add_assoc,
      ← Nat.add_mul,←hd]
    rcases part_step h hn with hx|⟨hx,hy⟩
    · rw [hx]
    have hm := source_eq h e hi (show partOf profile i+1 ≤ M from (inside h hn).1) hy
    rw [hx, hm, primitive,primitive,sum_range_succ]
    simp only [unit,Nat.sub_self,Nat.zero_mul,Nat.add_zero]

def localCredit (_v : ℕ → ℕ) (b t a : ℕ) :=
  localMass a * atCount b t 37 (cell a)

def endpointCredit (v : ℕ → ℕ) (b t a : ℕ) :=
  Z * primitive v b t (cell a) + localCredit v b t a

theorem anchored (h : Stationary profile) (e : Edges v) {k a : ℕ}
    (ha : Location v t i k a) (b : ℕ) :
    endpointCredit v b t a = Z*area profile b 37 t (foot a) +
      (clip t i k - pos profile (foot a)*Z)*scaled profile b 37 t (foot a) := by
  obtain ⟨hi,_,_,hc,hm⟩ := ha
  have hq : partOf profile (foot a) = cell a := by
    rw [partOf,ite_eq_left hi,hc]
  rw [areas h e hi.le,scaled,hq,endpointCredit,localCredit,hm]
  unfold pos ht
  ring

#print axioms part_step
#print axioms areas
#print axioms anchored
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
