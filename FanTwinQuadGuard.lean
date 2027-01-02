module
public import FanTwinQuadCut

/-! Both signed continuation bounds follow from the same chain. The
only maximum test occurs when reading the last pair of planes. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
open Raw
open Tide.Pack.Raw (addr memo rows test)
open Tide.Pack (memo_eq)
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1500000

structure Stage {u : Bool} (P : Plan u) (t : ℕ) (a b c e : Pair) : Prop where
  hits0 : ∀ s, Hits P s t (pick a s)
  hits1 : ∀ s, Hits P s (t-1) (pick b s)
  hits2 : ∀ s, Hits P s (t-2) (pick c s)
  hits3 : ∀ s, Hits P s (t-3) (pick e s)
  last : t=71 → ∀ s r, r<243 → r%3≠0 → test (peak u) (P.scan t s r) = true

variable {t : ℕ} {u : Bool} {P : Plan u} {a b c e v : Pair}

theorem initial : Stage P 0 base base base base := by
  exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega,
    fun _ h => by omega, fun h => by omega⟩

theorem stage_step (ht : t+1≤71) (h : Stage P t a b c e)
    (hg : Good u t a b c e v) : Stage P (t+1) v a b c := by
  have hv (s : Bool) : Close P s t (prev u t a b c e s) 4 :=
    current (by omega) (h.hits0 s) (h.hits1 s) (h.hits2 s) (h.hits3 s)
  have half (s : Bool) : Half u s t a b c e v := by cases s; exact hg.1; exact hg.2
  have at_row (s : Bool) (r : ℕ) (hr : r<243) (hx : r%3≠0) :
      ((! Tide.Pack.Raw.legal r) || memo (pick v s) (addr r) == P.scan (t+1) s r) = true ∧
      (t != 70 || test (peak u) (P.scan (t+1) s r)) = true := by
    have hr' := half s r (Nat.zero_le _) hr
    rw [Raw.check,ite_eq_right hx] at hr'
    dsimp only at hr'
    rw [mix_at (by omega) (hv s) (hv (!s)) hx,Bool.and_eq_true] at hr'
    exact hr'
  refine ⟨?_,h.hits0,h.hits1,h.hits2,?_⟩
  · intro s _ r hr hl
    have hx : r%3≠0 := by simp [Tide.Pack.Raw.legal] at hl; omega
    simpa only [hl,Bool.not_true,Bool.false_or,memo_eq,beq_iff_eq] using (at_row s r hr hx).1
  · intro ht' s r hr hs
    have h0 : (t != 70) = false := by rw [show t=70 by omega]; rfl
    have hh := (at_row s r hr hs).2
    rwa [h0,Bool.false_or] at hh

theorem paid (hc : Chain u t a b c e) (ht : t≤71) : Stage P t a b c e := by
  induction hc with
  | init => exact initial
  | next _ h ih => exact stage_step ht (ih (by omega)) h

theorem from_proof (p : Proof u) (s : Bool) (x : ℕ) (hx : x%3≠0) :
    logical u 71 s x ≤ peak u := by
  obtain ⟨_,_,_,_,h⟩ := p
  have h0 := (paid (P:=plan u) h le_rfl).last rfl s
  rw [show (plan u).scan = frame u from rfl] at h0
  exact cover le_rfl h0 x hx

#print axioms stage_step
#print axioms from_proof
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
end
