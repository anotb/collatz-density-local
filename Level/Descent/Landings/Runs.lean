module

public import Level.Descent.Landings.Moment

/-!
# Simultaneous bounds on distinct escaping components

Two trajectories belong to different components if they never meet, even at
different times. Draw a mark from each escaping component in each of k
successive octaves. None of these marks can coincide with each other or
with a minimum chosen below the first octave.
-/

@[expose] public section
namespace CollatzLocal.Ceiling
open Passage Finset

/-- Representatives of pairwise disjoint nonrepeating odd orbits below B. -/
structure Separate (A : Finset ℕ) (B : ℕ) : Prop where
  odd : ∀ x ∈ A, Odd x
  bound : ∀ x ∈ A, x ≤ B
  unique : ∀ x ∈ A, ∀ y ∈ A, ∀ i j : ℕ,
    collatzAccel^[i] x = collatzAccel^[j] y → x = y ∧ i = j

variable {A F : Finset ℕ} {B N : ℕ}

theorem Separate.marks (h : Separate A B) (hf : ∀ b ∈ F, Bottom b ∧ b ≤ B) (k : ℕ) :
    ∃ S : Finset ℕ, (∀ b ∈ S, Bottom b ∧ b ≤ B * 2 ^ k) ∧
      S.card = F.card + k * A.card := by
  classical
  induction k with
  | zero => exact ⟨F,by simpa using hf,by simp⟩
  | succ k ih =>
    obtain ⟨S,hS,hc⟩ := ih
    let M := B * 2 ^ k
    have hB : B ≤ M := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
    have hh (x : ℕ) (hx : x ∈ A) :
        ∃ b, M < b ∧ b ≤ 2 * M ∧ Bottom b ∧ ∃ j : ℕ, collatzAccel^[j] x = b := by
      obtain ⟨b,h1,h2,h3,h4⟩ := thin_minimum (h.odd x hx)
        (fun i j he => (h.unique x hx x hx i j he).2) ((h.bound x hx).trans hB)
      exact ⟨b,h1,by unfold rim at h2; omega,h3,h4⟩
    choose! f hfl hfu hfb hhit using hh
    have hinj : Set.InjOn f ↑A := by
      intro x hx y hy he
      obtain ⟨i,hi⟩ := hhit x hx
      obtain ⟨j,hj⟩ := hhit y hy
      exact (h.unique x hx y hy i j (hi.trans (he.trans hj.symm))).1
    have hd : Disjoint S (A.image f) := by
      refine disjoint_left.mpr fun b hb hb' => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb'
      exact (hfl x hx).not_ge (hS _ hb).2
    refine ⟨S ∪ A.image f,?_,?_⟩
    · rw [pow_succ, ← Nat.mul_assoc]
      intro b hb
      change Bottom b ∧ b ≤ M * 2
      rcases mem_union.mp hb with hb | hb
      · exact ⟨(hS b hb).1, (hS b hb).2.trans (Nat.le_mul_of_pos_right _ (by decide))⟩
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
        exact ⟨hfb x hx,(hfu x hx).trans_eq (Nat.mul_comm _ _)⟩
    · rw [card_union_of_disjoint hd,card_image_of_injOn hinj,hc,Nat.succ_mul,Nat.add_assoc]

/-- A bound at every finite observation time, including times chosen after
seeing the sample. The members of F may, for example, be cycle minima. -/
theorem cost_of_escape (h : Separate A B) (hf : ∀ b ∈ F, Bottom b ∧ b ≤ B)
    (k : ℕ) (hn : 2 ^ (4269617743 : ℕ) * (B * 2 ^ k) ≤ N) (T : ℕ) :
    N * (F.card + k * A.card) ≤ 2 ^ (3746232315 : ℕ) * totalMin N T := by
  obtain ⟨S,hS,hc⟩ := h.marks hf k
  rw [← hc]
  exact count_minima S hS hn T

/-- Arbitrarily long lists of octaves with a single sufficiently small
observed total rule out every nonrepeating positive orbit. -/
theorem repeats_of_small_means
    (h : ∀ B : ℕ, 0 < B → ∃ k N T : ℕ, 2 ^ (4269617743 : ℕ) * (B * 2 ^ k) ≤ N ∧
      2 ^ (3746232315 : ℕ) * totalMin N T < N * k) :
    ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ collatz^[i] x = collatz^[j] x := by
  apply ordinary_repeat_of_accel
  intro x hx
  obtain ⟨k,N,T,hn,hsmall⟩ := h x hx.pos
  by_contra! hi
  have hs : Separate {x} x := by
    refine ⟨by simpa using hx,by simp,?_⟩
    intro a ha b hb i j he
    obtain rfl := mem_singleton.mp ha
    obtain rfl := mem_singleton.mp hb
    exact ⟨rfl,le_antisymm (not_lt.mp fun hji => hi j i hji he.symm)
      (not_lt.mp fun hij => hi i j hij he)⟩
  apply hsmall.not_ge
  simpa only [card_empty, card_singleton, zero_add, mul_one] using
    cost_of_escape (F := ∅) hs (by simp) k hn T

end CollatzLocal.Ceiling
end
