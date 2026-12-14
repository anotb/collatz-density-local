module

public import Level.Count.Base.GateBatchRead

/-! The arithmetic verifier. Failure of any overflow guard invalidates a packet. -/

@[expose] public section
namespace CollatzLocal.Batch
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzPosDens.Level.FixedTime

variable {n t u j c : ℕ} {f : ℕ → ℕ}

theorem run_from (hn : n < base - 1) (ht : j + u ≤ 2048)
    (hf : Fits n (fun i => advance (f i) j))
    (hc : run (repeatOnes n) (mask n) u (vec n (fun i => advance (f i) j))
      (vec n (fun i => score j (f i))) (vec n (fun i => life j (f i))) = some c) :
    c = ∑ i ∈ range n, yes (j + u) (f i) := by
  induction u generalizing j with
  | zero =>
    rw [run, count_bits hn] at hc
    exact (Option.some.inj hc).symm
  | succ u ih =>
    rw [run] at hc
    split at hc
    · next hg =>
      have hstep : j + 1 ≤ 2048 := by omega
      have hm : (fun i => tmap (advance (f i) j)) = (fun i => advance (f i) (j + 1)) := by
        funext i
        exact (Function.iterate_succ_apply' ..).symm
      dsimp only at hc
      rw [score_move hstep hf, life_move hstep, move_eq hf, hm] at hc
      rw [show j + (u + 1) = j + 1 + u by omega]
      have hnew := moved (clean_of hf hg)
      rw [hm] at hnew
      exact ih (by omega) hnew hc
    · contradiction

theorem scan_eq (hn : n < base - 1) (ht : t ≤ 2048) (hf : Fits n f)
    (hc : scan n t (vec n f) = some c) : c = ∑ i ∈ range n, yes t (f i) := by
  have ha : (high - 1) * repeatOnes n = vec n (fun i => score 0 (f i)) := by
    rw [copies]
    simp only [score, oddCount, mul_zero, add_zero, Nat.sub_zero]
  have hb : high * repeatOnes n = vec n (fun i => life 0 (f i)) := by
    rw [copies]
    refine vec_congr fun i _ => ?_
    have h : Survives 0 (f i) := fun _ _ _ => by omega
    simp [life, h]
  rw [scan] at hc
  rw [ha] at hc
  have hu : run (repeatOnes n) (mask n) t (vec n f)
      (vec n (fun i => score 0 (f i))) (vec n (fun i => life 0 (f i))) = some c := by
    rw [← hb]
    exact hc
  simpa only [zero_add] using
    (run_from (j := 0) (u := t) (f := f) hn (by omega) hf hu)

end CollatzLocal.Batch
end
