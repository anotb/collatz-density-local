module

public import Level.Count.Selection.ProfilePayments
public import Level.Count.Lift.LiftWindow
public import Level.Count.Lift.LiftGroup
public import Level.Count.Lift.LiftShape
public import Level.Count.Shift.ShiftFamily
public import Level.Count.Shift.ShiftBridge

/-!
# Spending a prefix of released mark groups

The first family closes at the cut. The second may spend its remaining
potential on the suffix. The first family is always used first, even
when its next mark and the carried binary offset depend on past choices.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Gauss Finset

def Status (p : Profile) (a : Layout) (late : ℕ → ℕ) (W : ℕ → ℝ) (g e l : ℕ) : Prop :=
  ∃ E L : ℕ → ℕ, E 0 = 0 ∧ L 0 = 0 ∧ E g = e ∧ L g = l ∧
    ∀ i, 1 ≤ i → i ≤ g →
      E i ≤ E (i-1) + a.earlyGain late i ∧
      L i ≤ L (i-1) + lateGain p late i ∧
      (L i < L (i-1) + lateGain p late i → E i = 0) ∧
      (↑(E (i-1) + L (i-1) + a.earlyGain late i + lateGain p late i) : ℝ)
        ≤ (↑(E i + L i) : ℝ) + W i + 1414

variable {p : Profile} {a : Layout} {late f : ℕ → ℕ} {W w : ℕ → ℝ}
  {g e l e' l' i j : ℕ} {u : ℤ} {v : ℝ}

theorem Status.zero : Status p a late W 0 0 0 :=
  ⟨fun _ => 0,fun _ => 0,rfl,rfl,rfl,rfl,by intros; omega⟩

theorem Status.next (h : Status p a late W g e l)
    (he : e' ≤ e + a.earlyGain late (g+1)) (hl : l' ≤ l + lateGain p late (g+1))
    (ht : l' < l + lateGain p late (g+1) → e' = 0)
    (hc : (↑(e + l + a.earlyGain late (g+1) + lateGain p late (g+1)) : ℝ)
      ≤ (↑(e' + l') : ℝ) + W (g+1) + 1414) :
    Status p a late W (g+1) e' l' := by
  obtain ⟨E,L,hE,hL,rfl,rfl,hsteps⟩ := h
  refine ⟨Function.update E (g+1) e', Function.update L (g+1) l',
    by simp [hE], by simp [hL], by simp, by simp, ?_⟩
  intro i hi hi'
  rcases hi'.eq_or_lt with rfl | hlt
  · simp only [Function.update_self, Nat.add_sub_cancel,
      Function.update_of_ne (by omega : g ≠ g+1)]
    exact ⟨he,hl,ht,hc⟩
  simpa only [Function.update_of_ne (by omega : i ≠ g+1),
    Function.update_of_ne (by omega : i-1 ≠ g+1)] using hsteps i hi (by omega)

theorem Status.afford (h : Status p a late W g e l)
    (hneed : (∑ i ∈ range (g+1), W (i+1)) + (↑(1414*g : ℕ) : ℝ)
      ≤ (a.budget p late (g+1) : ℝ)) :
    W (g+1) ≤ ↑(e + l + a.earlyGain late (g+1) + lateGain p late (g+1)) := by
  obtain ⟨E,L,_,_,rfl,rfl,hsteps⟩ := h
  let A := fun i => lateGain p late i + a.earlyGain late i
  have hh := next_affordable (Q := fun k => E k + L k) (A := A)
    (W := W) (g := g) (by
      intro i hi hi'
      simpa only [A,← add_assoc,add_right_comm _ (lateGain p late i) (a.earlyGain late i)]
        using (hsteps i hi hi').2.2.2) hneed
  unfold A at hh
  rwa [← add_assoc, add_right_comm _ (lateGain p late _) (a.earlyGain late _)] at hh

theorem Status.reserve (h : Status p a late W a.groups e l)
    (ho : a.ordered late) (hr : v ≤ (a.reserve p late : ℝ))
    (hfull : (∑ i ∈ range a.groups, W (i+1)) + v + ↑(1414*a.groups : ℕ) ≤
      (a.budget p late a.groups : ℝ)) : v ≤ l := by
  obtain ⟨E,L,hE,hL,_,rfl,hsteps⟩ := h
  exact ordered_reserve ho hE hL hsteps hr hfull

def initialCap (p : Profile) (a : Layout) :=
  if a.cap = 0 then ordinary p else a.cap

def earlyRows (a : Layout) (late : ℕ → ℕ) := fun i => a.keep i - late i

structure Assignment (p : Profile) (j : ℕ) (a : Layout) (late : ℕ → ℕ) : Prop where
  regular : Regular p
  layout : Gauss.Fits p j a
  order : a.ordered late
  plain : a.cap = 0 → late = a.keep

theorem Assignment.nondecr (h : Assignment p j a late) (hi : 1 ≤ i) (hi' : i ≤ a.groups) :
    a.x (i-1) ≤ a.x i := (h.layout.group i hi hi').1.le

theorem Assignment.mono (h : Assignment p j a late) {k : ℕ}
    (hik : i ≤ k) (hk : k ≤ a.groups) : a.x i ≤ a.x k := by
  induction k with
  | zero => simp [Nat.eq_zero_of_le_zero hik]
  | succ k ih =>
    rcases hik.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact (ih (by omega) (by omega)).trans (h.nondecr (by omega) hk)

theorem Assignment.early (h : Assignment p j a late) (i : ℕ) :
    radius (earlyRows a late i) (initialCap p a) = a.earlyGain late i := by
  unfold initialCap
  split
  · rename_i he
    rw [h.plain he]
    simp [earlyRows,Layout.earlyGain]
  rfl

theorem Assignment.cap (h : Assignment p j a late) :
    initialCap p a ≤ 18 ∧ initialCap p a ≤ p.steps ∧
    ordinary p ≤ 18 ∧ ordinary p ≤ p.steps := by
  have hh := h.layout.cap
  unfold initialCap ordinary Profile.steps
  split_ifs <;> omega

abbrev Active (p : Profile) (a : Layout) (late : ℕ → ℕ) :=
  Family (earlyRows a late) (initialCap p a) × Family late (ordinary p)

abbrev points (g : ℕ) : Active p a late → ℕ :=
  priorityScore (Family.score g) (Family.score g)

abbrev action (u : ℤ) (g : ℕ) : Active p a late → ℤ → Active p a late → Prop :=
  priorityEdge (Family.step p.steps u g) (Family.score g) (Family.step p.steps u g)

theorem Assignment.counts (h : Assignment p j a late) (hi : i < a.groups) :
    earlyRows a late (i + 1) ≤ 18 ∧ late (i + 1) ≤ 18 := by
  have hj : i + 1 ≤ a.groups := hi
  have ht : lowTotal p ≤ 18 := by have := h.regular.total; split at this <;> omega
  have hl := h.order.1 (i+1) (by omega) hj
  have hk := (h.layout.group (i+1) (by omega) hj).2.1
  have hg := h.layout.groups.2
  unfold earlyRows
  unfold lowTotal at ht
  rcases (by omega : i+1 = 1 ∨ i+1 = 2 ∨ i+1 = 3) with h₁|h₁|h₁ <;>
    rw [h₁] at hk hl ⊢ <;> omega

theorem Assignment.offers (h : Assignment p j a late) (hu : u%2 = 1) (hg : g ≤ a.groups) :
    Offers (action (p:=p) (a:=a) (late:=late) u g) (points g) := by
  apply Offers.priority
  · apply Offers.parallel
    intro i hi
    exact Group.offers hu (h.counts ((mem_range.mp hi).trans_le hg)).1 h.cap.1 h.cap.2.1
  apply Offers.parallel
  intro i hi
  exact Group.offers hu (h.counts ((mem_range.mp hi).trans_le hg)).2 h.cap.2.2.1 h.cap.2.2.2

theorem Assignment.later (h : Assignment p j a late) (hu : u%2 = 1) :
    Offers (Family.step (f:=late) (cap:=ordinary p) p.steps u a.groups)
      (Family.score a.groups) := by
  apply Offers.parallel
  intro i hi
  exact Group.offers hu (h.counts (mem_range.mp hi)).2 h.cap.2.2.1 h.cap.2.2.2

def Layer (p : Profile) (a : Layout) (late : ℕ → ℕ) (u : ℤ) (W : ℕ → ℝ)
    (g X Y : ℕ) : Prop :=
  ∃ (s : Active p a late) (A B : ℕ),
    Family.Drew p.steps a.x g (a.x g) s.1 A ∧
    Family.Drew p.steps a.x g (a.x g) s.2 B ∧
    Status p a late W g (Family.score g s.1) (Family.score g s.2) ∧
    (X : ℤ) + (u*A + u*B) ≡ Y [ZMOD 2 ^ a.x g]

theorem Assignment.initial (h : Assignment p j a late) :
    Layer p a late u W 0 0 0 := by
  let s : Active p a late :=
    (Family.start (earlyRows a late) (initialCap p a), Family.start late (ordinary p))
  refine ⟨s,0,0,?_,?_,?_,?_⟩
  · rw [h.layout.start]
    exact Family.drew_start _ _ _ _
  · rw [h.layout.start]
    exact Family.drew_start _ _ _ _
  · simpa only [Family.score,parallelScore,range_zero,sum_empty] using
      (Status.zero (p:=p) (a:=a) (late:=late) (W:=W))
  simp

theorem Assignment.affordable (h : Assignment p j a late) {s : Active p a late} {A B : ℕ}
    (hA : Family.Drew p.steps a.x g (a.x g) s.1 A)
    (hB : Family.Drew p.steps a.x g (a.x g) s.2 B)
    (hs : Status p a late W g (Family.score g s.1) (Family.score g s.2))
    (hneed : (∑ i ∈ range (g+1), W (i+1)) + (↑(1414*g : ℕ) : ℝ)
      ≤ (a.budget p late (g+1) : ℝ)) :
    W (g+1) ≤ (points (g+1) s : ℝ) := by
  unfold points priorityScore
  rw [hA.gain,hB.gain,h.early]
  have hh := hs.afford hneed
  unfold lateGain at hh
  simpa only [Nat.cast_add,add_assoc,add_left_comm,add_comm] using hh

theorem Assignment.spent (h : Assignment p j a late) {s t : Active p a late} {A B m : ℕ} {z : ℤ}
    (hg : g+1 ≤ a.groups)
    (hA : Family.Drew p.steps a.x g (a.x g) s.1 A)
    (hB : Family.Drew p.steps a.x g (a.x g) s.2 B)
    (hs : Status p a late W g (Family.score g s.1) (Family.score g s.2))
    (hp : Path (action u (g+1)) m s t z)
    (hd : (points (g+1) s : ℝ) ≤ points (g+1) t + W (g+1) + 1414) :
    Status p a late W (g+1) (Family.score (g+1) t.1) (Family.score (g+1) t.2) := by
  have h₁ := hA.gain
  rw [h.early] at h₁
  have h₂ := hB.gain
  change Family.score (g+1) s.2 = Family.score g s.2 + lateGain p late (g+1) at h₂
  obtain ⟨w₁,w₂,hp₁,hp₂,_⟩ := hp.priority_split
  apply hs.next
  · rw [← h₁]
    apply hp₁.parallel_le
    intro i hi x v y he
    exact he.decreases (h.counts ((mem_range.mp hi).trans_le hg)).1 h.cap.1
  · rw [← h₂]
    apply hp₂.parallel_le
    intro i hi x v y he
    exact he.decreases (h.counts ((mem_range.mp hi).trans_le hg)).2 h.cap.2.2.1
  · rw [← h₂]
    intro ht
    exact hp.priority_zero (scoreB := Family.score (g+1)) ht
  unfold points priorityScore at hd
  rw [h₁,h₂] at hd
  rw [show Family.score g s.1 + Family.score g s.2 + a.earlyGain late (g+1) +
      lateGain p late (g+1) = Family.score g s.1 + a.earlyGain late (g+1) +
      (Family.score g s.2 + lateGain p late (g+1)) by ac_rfl]
  exact hd

theorem Offers.expand {S : Type} {edge : S → ℤ → S → Prop} {score : S → ℕ} {s : S}
    {m : ℕ} {c : ℝ} (h : Offers edge score)
    (hc : 0 ≤ c) (hs : 1000 * (c * sigma m) ≤ (score s : ℝ)) :
    Expands (shift c) (range (2 ^ m)) (Reach edge score m s (c * sigma m)) := by
  have hp := (h.plan m (mul_nonneg hc (sigma_pos m).le) hs).expands
  rwa [mul_div_cancel_right₀ _ (sigma_pos m).ne'] at hp

private theorem debit_upper (w : ℝ) (hw : 0 ≤ w) : debit w ≤ 1000*w+1414 := by
  unfold debit
  split <;> linarith

theorem Assignment.next_layer (h : Assignment p j a late) (hu : u%2 = 1)
    (hg : g + 1 ≤ a.groups) (hw : 0 ≤ w (g+1))
    (hneed : (∑ i ∈ range (g+1), windowPrice a.x w (i+1)) + (↑(1414*g : ℕ) : ℝ)
      ≤ (a.budget p late (g+1) : ℝ))
    {X Y : ℕ} (hl : Layer p a late u (windowPrice a.x w) g X Y) :
    Expands (shift (w (g+1))) (range (2 ^ (a.x (g+1)-a.x g)))
      (fun x y => Layer p a late u (windowPrice a.x w) (g+1)
        (pack (a.x g) (X,x)) (pack (a.x g) (Y,y))) := by
  let m := a.x (g+1)-a.x g
  have hcut : a.x g + m = a.x (g+1) :=
    Nat.add_sub_of_le (h.nondecr (by omega) hg)
  obtain ⟨s,A,B,hA,hB,hs,he⟩ := hl
  have hcost : 1000 * (w (g+1) * sigma m) ≤ (points (g+1) s : ℝ) :=
    h.affordable (s:=s) hA hB hs hneed
  have hex := (h.offers hu hg).expand hw hcost
  obtain ⟨f,hf,hit⟩ := lift_offset m he
  apply hex.transport id f (Set.bijOn_id _) hf
  intro x _ y _ hxy
  obtain ⟨t,z,hpath,hprice,hz⟩ := hxy
  have hdebit : (points (g+1) s : ℝ) ≤
      points (g+1) t + windowPrice a.x w (g+1) + 1414 := by
    have := debit_upper (w (g+1) * sigma m) (mul_nonneg hw (sigma_pos m).le)
    change _ ≤ (points (g+1) t : ℝ) + 1000 * (w (g+1) * sigma m) + 1414
    linarith only [this, hprice]
  have hstep := h.spent (s:=s) (t:=t) hg hA hB hs hpath hdebit
  have hprev (i : ℕ) (hi : i < g+1) : a.x i ≤ a.x g := h.mono (by omega) (by omega)
  obtain ⟨z₁,z₂,h₁,h₂,hz'⟩ := hpath.priority_split
  obtain ⟨A',hA',ha'⟩ := hA.release.advance hprev h₁ h.cap.2.1
  obtain ⟨B',hB',hb'⟩ := hB.release.advance hprev h₂ h.cap.2.2.2
  rw [hcut] at hA' hB'
  refine ⟨t,A',B',hA',hB',hstep,?_⟩
  have hmod := hit x y z hz
  rw [hcut,hz'] at hmod
  rw [ha',hb',show u * (A:ℤ) + 2 ^ a.x g * z₁ + (u * (B:ℤ) + 2 ^ a.x g * z₂) =
      u*A + u*B + 2 ^ a.x g * (z₁+z₂) by ring]
  exact hmod

theorem Assignment.nested (h : Assignment p j a late) (hu : u%2 = 1)
    (hw : ∀ i, 1 ≤ i → i ≤ a.groups → 0 ≤ w i)
    (hb : ∀ i, 1 ≤ i → i ≤ a.groups →
      (∑ k ∈ range i, windowPrice a.x w (k+1)) + (↑(1414*(i-1) : ℕ) : ℝ)
        ≤ (a.budget p late i : ℝ)) (hg : g ≤ a.groups) :
    Nested a.x w g (Layer p a late u (windowPrice a.x w) g) := by
  induction g with
  | zero => exact h.initial
  | succ g ih =>
    refine ⟨_, ih (by omega), ?_⟩
    intro X _ Y _ hXY
    exact h.next_layer hu hg (hw _ (by omega) hg) (hb (g+1) (by omega) hg) hXY

end CollatzLocal.Narrow.LiftReplay
end
