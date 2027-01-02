module
public import FanTwinReadDigit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The final pair contributes precisely the state-dependent transfer. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset Prefix Look Forecast Read
open scoped Classical
set_option maxHeartbeats 1850000

variable {A : Finset ℕ} {r : ℕ → ℕ} {i n k Z J y : ℕ} {a : Item} {u v : Bool}

private theorem front (A : Finset ℕ) (r : ℕ → ℕ) (x i j k y : ℕ)
    (b c : Bool) (w : List Bool) :
    boost A r x i j k y (b::c::w) =
      (if 71 ≤ j then 1 + lift A r (i+w.length) x ((-1:ℝ)^k) y b c else 1) *
      boost A r x i (j+1) (k+bit b) (move y b) (c::w) := by rw [boost]

private theorem split_boost (A : Finset ℕ) (r : ℕ → ℕ) (x i j k y : ℕ)
    (w : List Bool) (v u : Bool) :
    boost A r x i j k y (w ++ [v,u]) =
      boost A r x (i+1) j k y (w ++ [v]) *
      (if 71 ≤ j+w.length then 1+lift A r i x ((-1:ℝ)^(k+rank w)) (walk y w) v u else 1) := by
  induction w generalizing j k y with
  | nil => simp [rank,walk,boost]
  | cons b w ih =>
    specialize ih (j+1) (k+bit b) (move y b)
    cases w with
    | nil =>
      simp only [List.cons_append,List.nil_append] at ih ⊢
      rw [front,front A r x (i+1) j k y,ih]
      simp [rank,walk,mul_assoc]
    | cons c w =>
      simp only [List.cons_append] at ih ⊢
      rw [front,front A r x (i+1) j k y,ih]
      simp only [List.length_append,List.length_cons,List.length_nil,rank,walk,mul_assoc]
      simp only [show i+(w.length+(0+1+1)) = i+1+(w.length+(0+1)) by omega,
        show j+(w.length+1+1) = j+1+(w.length+1) by omega,
        Nat.add_assoc k]

private theorem undo_agree {y t : ℕ} (h : t%243 = y%243) (u : Bool) :
    chi (undo t u) = chi (undo y u) := by
  apply chi_congr
  cases u <;> simp [undo,bit] <;> omega

theorem fee_pair (h : Slice A r i (1+n) k Z J y a) {w : List Bool}
    (hw : w ++ [v,u] = a.2) :
    fee A r i n k Z J y u =
      (if 71 ≤ w.length then
        1+lift A r i a.1 ((-1:ℝ)^rank w) (walk a.1 w) v u else 1) := by
  have hn := h.len
  rw [← hw,List.length_append] at hn
  have hl : n = w.length + 1 := by simp at hn; omega
  have hs : (w ++ [v]) ++ [u] = a.2 := by simpa using hw
  have hp := h.eqn
  have hk := h.weight
  rw [← hw] at hp hk
  obtain ⟨hf,hg⟩ := forecasts A r y hp hk
  have hd := h.eqn
  have hr := h.weight
  have hlaw := h.path
  have hm := h.last
  rw [← hs] at hd hr hlaw hm
  have hs' := share h.mem hd hr
  have hu := (snoc_good hlaw).2
  rw [snoc_walk,snoc_walk] at hm
  rw [snoc_walk] at hu
  have hb := chi_congr (undo_mod hu hm)
  have hc : move (move (walk a.1 w) v) u % 3 ≠ 0 := by have := h.end_unit; omega
  have he : p (walk a.1 w) v u = coin y u := by
    rw [p,maskP_coin _ _ hc,coin,coin,chi_congr hm]
  rw [fee,adj]
  by_cases h71 : 71 ≤ w.length
  · rw [ite_eq_left (show 72 ≤ n by omega),ite_eq_left h71,hs',hf,hg,coin_flip,
      lift,mult,diag,edgeB,Read.B,side,he,hb,undo_agree hm]
    ring
  · rw [ite_eq_right (show ¬72 ≤ n by omega),ite_eq_right h71]

theorem peel_boost (h : Slice A r i (1+n) k Z J y a) (he : block n a = [u]) :
    boost A r a.1 i 0 0 a.1 a.2 =
      boost A r a.1 (i+1) 0 0 a.1 (Prefix.cut n a).2 * fee A r i n k Z J y u := by
  have hr := recover_snoc he
  generalize (Prefix.cut n a).2 = w at hr ⊢
  cases w using List.reverseRecOn with
  | nil =>
    have hn := h.len
    rw [← hr] at hn
    have h0 : n = 0 := by simp at hn; omega
    rw [← hr,h0]
    simp [boost,fee,adj]
  | append_singleton t v =>
    have hw : t ++ [v,u] = a.2 := by simpa using hr
    rw [fee_pair h hw,← hw,split_boost,Nat.zero_add,Nat.zero_add]

#print axioms peel_boost

end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
