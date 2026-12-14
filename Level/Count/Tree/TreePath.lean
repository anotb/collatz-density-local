module

public import Level.Five.BlockTrace
public import Level.FixedTime.Word

/-!
# Disjoint inverse branches for the shortcut map

At every split, the predecessor immediately before the parent is even
on the principal branch and odd on the other branch. This separates
the two subtrees even when a child takes two shortcut steps to return.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open FourRoute Finset CollatzPosDens.Level.FixedTime

def Leads (z x : ℕ) : Prop := ∃ i, tmap^[i] z = x

variable {x y z u v d j E X D : ℕ}

theorem Leads.refl (x : ℕ) : Leads x x := ⟨0,rfl⟩

theorem Leads.trans (h : Leads z y) (g : Leads y x) : Leads z x := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨k,hk⟩ := g
  exact ⟨k+i, by rw [Function.iterate_add_apply, hi, hk]⟩

theorem trace_leads (h : Trace x y j E) : tmap^[E] y = x := by
  induction h with
  | refl => rfl
  | doubles h d ih => rw [Function.iterate_add_apply, tmap_iterate_two_pow_mul, ih]
  | @letter y r e k t h hk ht he ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hs : tmap t = 2 ^ k * y := by
      rw [tmap, if_neg (by rw [Nat.odd_iff.mp ht]; decide), he, pow_succ', mul_assoc]
      omega
    rw [Function.iterate_add_apply, Function.iterate_succ_apply, hs,
      tmap_iterate_two_pow_mul, ih]

private theorem five_aperiodic : ¬ TPeriodic 5 := by
  have h : Trace 1 5 1 4 :=
    (Trace.refl (by decide : 0 < 1)).letter (by decide : 1 ≤ 4) ⟨2,rfl⟩ rfl
  exact not_tPeriodic_of_collatzAccel ⟨2,rfl⟩ (by decide) (h.accel odd_one ⟨2,rfl⟩)

private theorem five_unique {i k : ℕ} (hi : tmap^[i] z = 5) (hk : tmap^[k] z = 5) :
    i = k := by
  have key : ∀ a b : ℕ, tmap^[a] z = 5 → tmap^[b] z = 5 → ¬ a < b := by
    intro a b ha hb hlt
    refine five_aperiodic ⟨b-a, by omega, ?_⟩
    conv_lhs => rw [← ha]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hb]
  exact le_antisymm (le_of_not_gt (key _ _ hk hi)) (le_of_not_gt (key _ _ hi hk))

theorem principal_leads (x : ℕ) : Leads (4*x) x := ⟨2,tmap_iterate_two_pow_mul 2 x⟩

/-- A legal second arm, with a possible final doubling to restore the digit 2. -/
def Second (x y : ℕ) : Prop :=
  y % 3 = 2 ∧ ∃ z d : ℕ, d ≤ 1 ∧ Odd z ∧ 3*z+1 = 2*x ∧ y = 2^d*z

theorem Second.trace (s : Second x y) : ∃ e, Trace x y 1 e := by
  obtain ⟨_,z,d,_,hz,hz',rfl⟩ := s
  have h := (Trace.refl (by omega : 0 < x)).letter (by decide : 1 ≤ 1) hz hz'
  exact ⟨1+d,h.doubles d⟩

theorem Second.leads (s : Second x y) : Leads y x := by
  obtain ⟨e,h⟩ := s.trace
  exact ⟨e,trace_leads h⟩

theorem Second.lt (s : Second x y) (hx : 4*x < X) : y < X := by
  obtain ⟨_,z,d,hd,_,hz,rfl⟩ := s
  have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  omega

theorem Second.separate (s : Second x y) (hx : Leads x 5)
    (hp : Leads z (4*x)) (hs : Leads z y) : False := by
  obtain ⟨_,a,d,_,ha,he,rfl⟩ := s
  obtain ⟨i,hi⟩ := hp
  obtain ⟨k,hk⟩ := hs
  obtain ⟨b,hb⟩ := hx
  have h₁ : tmap^[i+1] z = 2*x := by
    rw [Function.iterate_succ_apply', hi, show 4*x = 2*(2*x) by omega, tmap_two_mul]
  have h₂ : tmap^[d+k] z = a := by
    rw [Function.iterate_add_apply, hk, tmap_iterate_two_pow_mul]
  have ht : tmap a = x := by
    rw [tmap, if_neg (by rw [Nat.odd_iff.mp ha]; decide), he]
    omega
  have h₃ : tmap^[b + (i+1+1)] z = 5 := by
    rw [Function.iterate_add_apply, Function.iterate_succ_apply', h₁, tmap_two_mul, hb]
  have h₄ : tmap^[b + (d+k+1)] z = 5 := by
    rw [Function.iterate_add_apply, Function.iterate_succ_apply', h₂, ht, hb]
  have heq := Nat.succ.inj (Nat.add_left_cancel (five_unique h₃ h₄))
  rw [heq, h₂] at h₁
  have := Nat.odd_iff.mp ha
  omega

structure Cut (X D x : ℕ) (U : Finset ℕ) : Prop where
  below : ∀ u ∈ U, u < X
  paths : ∀ u ∈ U, ¬3 ∣ u ∧ ∃ j ≤ D, ∃ e, Trace 5 u j e
  parent : ∀ u ∈ U, Leads u x
  apart : ∀ u ∈ U, ∀ v ∈ U, ∀ z, Leads z u → Leads z v → u = v

theorem Cut.single (hx : x < X) (hu : x % 3 = 2) (hj : j ≤ D) (h : Trace 5 x j E) :
    Cut X D x {x} := by
  constructor
  · intro u hu'
    rwa [mem_singleton.mp hu']
  · intro u hu'
    rw [mem_singleton.mp hu']
    exact ⟨by omega,j,hj,E,h⟩
  · intro u hu'
    rw [mem_singleton.mp hu']
    exact Leads.refl _
  · intro u hu' v hv _ _ _
    exact (mem_singleton.mp hu').trans (mem_singleton.mp hv).symm

variable {U V : Finset ℕ}

theorem Cut.up (h : Cut X D y U) (hp : Leads y x) : Cut X D x U :=
  ⟨h.below,h.paths,fun u hu => (h.parent u hu).trans hp,h.apart⟩

theorem Cut.join (h : Cut X D (4*x) U) (g : Cut X D y V)
    (s : Second x y) (hx : Leads x 5) : Disjoint U V ∧ Cut X D x (U ∪ V) := by
  have sep (u) (hu : u ∈ U) (v) (hv : v ∈ V) (z) (a : Leads z u) (b : Leads z v) :
      False := s.separate hx (a.trans (h.parent u hu)) (b.trans (g.parent v hv))
  refine ⟨disjoint_left.mpr (fun u hu hv => sep u hu u hv u (.refl _) (.refl _)), ?_⟩
  constructor
  · intro u hu
    exact (mem_union.mp hu).elim (h.below u) (g.below u)
  · intro u hu
    exact (mem_union.mp hu).elim (h.paths u) (g.paths u)
  · intro u hu
    exact (mem_union.mp hu).elim ((h.up (principal_leads x)).parent u) ((g.up s.leads).parent u)
  · intro u hu v hv z a b
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact h.apart u hu v hv z a b
    · exact (sep u hu v hv z a b).elim
    · exact (sep v hv u hu z b a).elim
    · exact g.apart u hu v hv z a b

end CollatzLocal.Narrow
end
