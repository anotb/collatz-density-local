module
public import D37TrimGeom
public import D37OpenLiteMachine

/-! Physical motion at the exact releases and shortened clock. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Trim
open Finset _root_.CollatzLocal.Narrow.LiftReplay Bellman
open scoped Pointwise
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open Opening Opening.Physical
def live (a : Physical) (p : ℕ) : Live
  | [], _, _, H => Readings 13 a.x a.y (a.m+a.e) a.cost (Pass.motion p) H ∧ H ≤ 6*a.volume
  | b::bs, t, s, H =>
    b.f.n ≤ (Pass.motion p).length ∧ b.f.v ≤ 10 ∧
    a.Closing b.e b.f.v ∧ Ordered p a.m b.f.n b.e b.f.v bs ∧
    a.Rows t b.f.v (active p b.f.n) (used s) H

variable {p : ℕ} {a : Physical} {bs : List Part}

theorem machine (av : Available a.x a.y a.m a.e a.U a.cost)
    (hcost : a.cost = clock p) (he : a.e ≤ 57)
    (hlen : (Pass.motion p).length ≤ 6) : Machine (live a p) := by
  constructor
  · intro b bs t s H h _
    rw [live] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.quiet⟩
  · intro b bs t s H i h _ hi hu
    rw [live] at h ⊢
    obtain ⟨hn,hv,hc,ho,hr⟩ := h
    have hi' : i < (active p b.f.n).length := by rwa [active_len hn]
    exact ⟨hn,hv,hc,ho,hr.mark (by omega) hi' hu
      (fun _ _ => used_bump (by omega : used s i < 15))⟩
  · intro b bs s H h
    rw [live] at h
    obtain ⟨hn,hv,hc,ho,hr⟩ := h
    cases bs with
    | nil =>
      rw [Ordered] at ho
      obtain ⟨K,hk,hb,hm⟩ := hr.finish hc
      unfold active at hk hb
      rw [ho.1,List.take_length] at hk hb
      rw [List.length_reverse] at hb
      refine ⟨K,?_,hm⟩
      rw [live]
      exact ⟨hk.perm (List.reverse_perm _),hb.trans (Nat.mul_le_mul_right _ hlen)⟩
    | cons c cs =>
      rw [Ordered] at ho
      obtain ⟨h₁,h₂,h₃,h₄,h₅,_,h₆,h₇⟩ := ho
      obtain ⟨K,hk,hm⟩ := hr.clip hc h₃
      refine ⟨K,?_,hm⟩
      rw [live]
      refine ⟨h₂,by omega,close av h₄ h₅,h₇,?_⟩
      let ls := (((Pass.motion p).take c.f.n).drop b.f.n).reverse
      have heq : active p c.f.n = ls ++ active p b.f.n := by
        unfold active ls
        rw [← List.reverse_append,← show ((Pass.motion p).take c.f.n).take b.f.n =
            (Pass.motion p).take b.f.n by rw [List.take_take,min_eq_left h₁],
          List.take_append_drop]
      rw [heq]
      apply hk.add
      · intro j hj
        have := h₆ j (List.mem_reverse.mp hj)
        rw [hcost]
        omega
      · intro i hi
        have hl : ls.length = c.f.n-b.f.n := by
          simp [ls,min_eq_left h₂]
        rw [hl,active_len hn] at hi
        rw [hl]
        exact used_carry h₁ (by omega : i < c.f.n)

theorem start (av : Available a.x a.y a.m a.e a.U a.cost)
    (hcost : a.cost = clock p) (he : a.e ≤ 57)
    (order : Ordered p a.m 0 0 10 bs) : live a p bs 0 0 0 := by
  cases bs with
  | nil =>
    rw [Ordered] at order
    have hl : (Pass.motion p) = [] := List.length_eq_zero_iff.mp order.1.symm
    rw [live,hl]
    exact ⟨.nil,Nat.zero_le _⟩
  | cons b bs =>
    rw [Ordered] at order
    obtain ⟨_,hn,hv,ht,hb,_,hs,ho⟩ := order
    rw [live]
    refine ⟨hn,hv,close av ht hb,ho,?_⟩
    have hz : a.Rows 0 b.f.v [] (fun _ => 0) 0 := by rw [Rows]
    have ha : ∀ j ∈ active p b.f.n, a.m+a.e ≤ a.cost j+0 := by
      intro j hj
      have h := hs j (by rw [List.drop_zero]; exact List.mem_reverse.mp hj)
      rw [hcost]
      omega
    simpa only [List.append_nil] using hz.add (g:=used 0) ha (by simp [used])

#print axioms machine
#print axioms start

theorem realizes {p c : ℕ} {bs : List Part}
    (angular : Angular) (hl : (Pass.motion p).length ≤ 6)
    (order : Ordered p (width p) 0 0 10 bs)
    (fit : Bellman.Fits (width p) (Lite.shift p) c 0 bs)
    (hc : 0 < c) (game : Game (frames bs) 0 c) :
    ∀ x y e U : ℕ, e ≤ 57 → Available x y (width p) e U (clock p) →
      Gauss.Expands (Gauss.shift ((Lite.shift p : ℝ)/512)) (range (2^width p))
        (Displaced x y (width p) e U (clock p) (Pass.motion p)) := by
  intro x y e U he av
  let a : Physical := ⟨x,y,width p,e,U,clock p⟩
  have h := angular (machine (a:=a) av rfl he hl)
    (start av rfl he order) fit hc game
  have eq :
      (fun i j : ℕ => ∃ H, live a p [] a.m 0 H ∧ j ≡ i+H [MOD 2^a.m]) =
      Displaced x y a.m e U (clock p) (Pass.motion p) := by
    funext i j
    apply propext
    simp only [live,Displaced,Physical.volume, a, ← and_assoc]
    rw [show 6 * (2^width p*3^14*U) =
      2^width p*3^14*(6*U) by ring]
  rw [← eq]
  exact h


#print axioms realizes

end CollatzLocal.Narrow.DensityRoute.Port.Trim
end
