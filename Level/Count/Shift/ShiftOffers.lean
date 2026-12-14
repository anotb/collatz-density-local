module

public import Level.Count.Lift.LiftPath
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Function.Basic

/-!
# Combining independent digit changes

A parallel step uses one member of the active set. A priority step
uses the first group as long as it has positive score. In either case
the component paths retain the full clock length. A step on another
component becomes a skipped bit.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset

variable {m : ℕ} {v : ℤ}

section Transfer

variable {A B : Type} {e : A → ℤ → A → Prop} {score : A → ℕ}
  {e' : B → ℤ → B → Prop} {score' : B → ℕ} {s t : A}

private theorem Response.lift (h : Response e score s) (f : A → B) (x : B)
    (he : ∀ u y, e s u y → e' x u (f y))
    (hs : ∀ y d, score s ≤ score y + d → score' x ≤ score' (f y) + d) :
    Response e' score' x := by
  obtain ⟨a,z,ha,hz,h₁,h₂⟩ := h
  refine ⟨f a,z,he _ _ ha,hz,hs _ _ h₁,?_⟩
  rcases h₂ with h₂ | ⟨b,w,d,hb,hw,hd,hl,hh⟩
  · exact .inl (hs _ _ h₂)
  exact .inr ⟨f b,w,d,he _ _ hb,hw,hd,hs _ _ hl,hs _ _ hh⟩

theorem Path.score_le (h : Path e m s t v)
    (hm : ∀ {a z b}, e a z b → score b ≤ score a) : score t ≤ score s := by
  induction h with
  | stop => exact le_rfl
  | skip _ ih => exact ih
  | take a _ ih => exact ih.trans (hm a)

end Transfer

section Parallel

variable {ι : Type} {S : ι → Type}

def parallelScore (I : Finset ι) (score : ∀ i, S i → ℕ) (s : ∀ i, S i) : ℕ :=
  ∑ i ∈ I, score i (s i)

variable [DecidableEq ι]

def parallelEdge (I : Finset ι) (edge : ∀ i, S i → ℤ → S i → Prop)
    (s : ∀ i, S i) (v : ℤ) (t : ∀ i, S i) : Prop :=
  ∃ i ∈ I, ∃ u, edge i (s i) v u ∧ t = Function.update s i u

variable {I : Finset ι} {edge : ∀ i, S i → ℤ → S i → Prop}
    {score : ∀ i, S i → ℕ} {s t : ∀ i, S i}

theorem parallelScore_update (I : Finset ι) (score : ∀ i, S i → ℕ)
    (s : ∀ i, S i) {i : ι} (hi : i ∈ I) (x : S i) :
    parallelScore I score (Function.update s i x) =
      (∑ j ∈ I.erase i, score j (s j)) + score i x := by
  rw [parallelScore, ← sum_erase_add _ _ hi, Function.update_self]
  refine congrArg (· + score i x) (sum_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem Offers.parallel (I : Finset ι) (h : ∀ i ∈ I, Offers (edge i) (score i)) :
    Offers (parallelEdge I edge) (parallelScore I score) := by
  intro s hs
  obtain ⟨i,hi,hpos⟩ : ∃ i ∈ I, 0 < score i (s i) := by
    by_contra hn
    have hz (i : ι) (hi : i ∈ I) : score i (s i) = 0 :=
      Nat.eq_zero_of_le_zero (le_of_not_gt fun h₀ => hn ⟨i,hi,h₀⟩)
    exact hs.ne' (sum_eq_zero hz)
  refine (h i hi (s i) hpos).lift (fun x => Function.update s i x) s ?_ ?_
  · exact fun v t he => ⟨i,hi,t,he,rfl⟩
  intro y d hy
  rw [parallelScore_update I score s hi, parallelScore, ← sum_erase_add _ _ hi]
  omega

theorem Path.parallel_split (h : Path (parallelEdge I edge) m s t v) :
    ∃ a : ι → ℤ, (∀ i ∈ I, Path (edge i) m (s i) (t i) (a i)) ∧
      (∀ i ∉ I, s i = t i) ∧ v = ∑ i ∈ I, a i := by
  induction h with
  | stop s =>
    exact ⟨fun _ => 0, fun _ _ => .stop _, fun _ _ => rfl, by simp⟩
  | skip _ ih =>
    obtain ⟨a,ha,hrest,he⟩ := ih
    exact ⟨fun i => 2 * a i, fun i hi => (ha i hi).skip, hrest, by rw [he, mul_sum]⟩
  | @take m s t u v z step _ ih =>
    obtain ⟨i,hi,x,hx,rfl⟩ := step
    obtain ⟨a,ha,hrest,he⟩ := ih
    refine ⟨fun j => (if j = i then v else 0) + 2 * a j, ?_, ?_, ?_⟩
    · intro j hj
      change Path (edge j) (m + 1) (s j) (u j) ((if j = i then v else 0) + 2 * a j)
      have hpath := ha j hj
      by_cases heq : j = i
      · subst j
        rw [Function.update_self] at hpath
        rw [ite_eq_left rfl]
        exact .take hx hpath
      rw [Function.update_of_ne heq] at hpath
      rw [ite_eq_right heq, zero_add]
      exact hpath.skip
    · intro j hj
      have hj' : j ≠ i := fun he => hj (he.symm ▸ hi)
      simpa only [Function.update_of_ne hj'] using hrest j hj
    rw [sum_add_distrib, ← mul_sum, ← he]
    simp [hi]

theorem Path.parallel_coord_le (h : Path (parallelEdge I edge) m s t v)
    (hm : ∀ i ∈ I, ∀ {a z b}, edge i a z b → score i b ≤ score i a) (i : ι) :
    score i (t i) ≤ score i (s i) := by
  obtain ⟨_,ha,hrest,_⟩ := h.parallel_split
  by_cases hi : i ∈ I
  · exact (ha i hi).score_le (hm i hi)
  rw [hrest i hi]

theorem Path.parallel_le (h : Path (parallelEdge I edge) m s t v)
    (hm : ∀ i ∈ I, ∀ {a z b}, edge i a z b → score i b ≤ score i a) :
    parallelScore I score t ≤ parallelScore I score s :=
  sum_le_sum (fun i _ => h.parallel_coord_le hm i)

end Parallel

section Priority

variable {A B : Type}

def priorityScore (scoreA : A → ℕ) (scoreB : B → ℕ) (s : A × B) : ℕ :=
  scoreA s.1 + scoreB s.2

def priorityEdge (eA : A → ℤ → A → Prop) (scoreA : A → ℕ) (eB : B → ℤ → B → Prop)
    (s : A × B) (v : ℤ) (t : A × B) : Prop :=
  (0 < scoreA s.1 ∧ eA s.1 v t.1 ∧ t.2 = s.2) ∨
    (scoreA s.1 = 0 ∧ t.1 = s.1 ∧ eB s.2 v t.2)

variable {eA : A → ℤ → A → Prop} {eB : B → ℤ → B → Prop}
  {scoreA : A → ℕ} {scoreB : B → ℕ} {s t : A × B}

theorem Offers.priority (hA : Offers eA scoreA) (hB : Offers eB scoreB) :
    Offers (priorityEdge eA scoreA eB) (priorityScore scoreA scoreB) := by
  rintro ⟨a,b⟩ hp
  change 0 < scoreA a + scoreB b at hp
  by_cases h : 0 < scoreA a
  · refine (hA a h).lift (fun t => (t,b)) (a,b) ?_ ?_
    · exact fun _ _ he => .inl ⟨h,he,rfl⟩
    intro y d hy
    change scoreA a + scoreB b ≤ scoreA y + scoreB b + d
    omega
  refine (hB b (by omega)).lift (fun t => (a,t)) (a,b) ?_ ?_
  · exact fun _ _ he => .inr ⟨Nat.eq_zero_of_le_zero (le_of_not_gt h),rfl,he⟩
  intro y d hy
  change scoreA a + scoreB b ≤ scoreA a + scoreB y + d
  omega

theorem Path.priority_split (h : Path (priorityEdge eA scoreA eB) m s t v) :
    ∃ vA vB, Path eA m s.1 t.1 vA ∧ Path eB m s.2 t.2 vB ∧ v = vA + vB := by
  induction h with
  | stop s => exact ⟨0,0,.stop _,.stop _,rfl⟩
  | skip _ ih =>
    obtain ⟨a,b,ha,hb,he⟩ := ih
    exact ⟨2*a,2*b,ha.skip,hb.skip,by rw [he, mul_add]⟩
  | @take m s t u v z step _ ih =>
    obtain ⟨a,b,ha,hb,he⟩ := ih
    rcases step with ⟨_,h₁,h₂⟩ | ⟨_,h₁,h₂⟩
    · rw [h₂] at hb
      exact ⟨v + 2*a,2*b,.take h₁ ha,hb.skip,by rw [he]; ring⟩
    rw [h₁] at ha
    exact ⟨2*a,v + 2*b,ha.skip,.take h₂ hb,by rw [he]; ring⟩

private theorem Path.priority_status (h : Path (priorityEdge eA scoreA eB) m s t v) :
    (scoreA s.1 = 0 → scoreA t.1 = 0) ∧ (t.2 = s.2 ∨ scoreA t.1 = 0) := by
  induction h with
  | stop => exact ⟨id, .inl rfl⟩
  | skip _ ih => exact ih
  | take step _ ih =>
    rcases step with ⟨hpos,_,he⟩ | ⟨hz,he,_⟩
    · exact ⟨fun h => (hpos.ne' h).elim, ih.2.imp_left (fun h => h.trans he)⟩
    have hz' := ih.1 (by rw [he]; exact hz)
    exact ⟨fun _ => hz', .inr hz'⟩

/-- The second group can only change after the first is exhausted. -/
theorem Path.priority_zero (h : Path (priorityEdge eA scoreA eB) m s t v)
    (hdrop : scoreB t.2 < scoreB s.2) : scoreA t.1 = 0 := by
  refine h.priority_status.2.resolve_left fun he => ?_
  rw [he] at hdrop
  exact lt_irrefl _ hdrop

theorem Path.priority_first_le (h : Path (priorityEdge eA scoreA eB) m s t v)
    (hm : ∀ {a z b}, eA a z b → scoreA b ≤ scoreA a) : scoreA t.1 ≤ scoreA s.1 := by
  obtain ⟨_,_,ha,_,_⟩ := h.priority_split
  exact ha.score_le hm

theorem Path.priority_second_le (h : Path (priorityEdge eA scoreA eB) m s t v)
    (hm : ∀ {a z b}, eB a z b → scoreB b ≤ scoreB a) : scoreB t.2 ≤ scoreB s.2 := by
  obtain ⟨_,_,_,hb,_⟩ := h.priority_split
  exact hb.score_le hm

theorem Path.priority_le (h : Path (priorityEdge eA scoreA eB) m s t v)
    (ha : ∀ {a z b}, eA a z b → scoreA b ≤ scoreA a)
    (hb : ∀ {a z b}, eB a z b → scoreB b ≤ scoreB a) :
    priorityScore scoreA scoreB t ≤ priorityScore scoreA scoreB s :=
  Nat.add_le_add (h.priority_first_le ha) (h.priority_second_le hb)

end Priority

end CollatzLocal.Narrow.LiftReplay
end
