module
public import FanTwinReadPeel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Conservation of the decoder budget at each occupied prefix. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset Prefix Look Forecast Read
open scoped Classical
set_option maxHeartbeats 1850000

variable {A : Finset ℕ} {r : ℕ → ℕ} {i n k Z J y : ℕ} {a : Item} {u v : Bool}

variable {S : Finset Item}

def pay (A : Finset ℕ) (r : ℕ → ℕ) (i n : ℕ) (a : Item) : ℝ :=
  amount A r i n a * boost A r a.1 i 0 0 a.1 a.2

private theorem leaf (h : ∀ a ∈ S, Slice A r i 0 k Z J y a) :
    (∑ a ∈ S, pay A r i 0 a) ≤ slots A r i Z J := by
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (Read.budget h)
  intro a ha
  have hn : a.2 = [] := List.length_eq_zero_iff.mp (h a ha).len
  simp only [pay,hn,boost,mul_one]

private theorem branch (h : Slice A r i (1+n) k Z J y a) (he : block n a = [u]) :
    pay A r i (1+n) a * pool A r (coin y) i 1 k Z J =
      2^1 * (qprod (coin y) [u] * pay A r (i+1) n (Prefix.cut n a)) *
        slots A r i Z J * fee A r i n k Z J y u := by
  rw [pay,peel_boost h he,mul_right_comm,Read.reweight h he,pay]
  simp only [show (Prefix.cut n a).1 = a.1 from rfl]
  ring

private theorem combine (hy : y % 3 ≠ 0) (h : ∀ a ∈ S, Slice A r i (1+n) k Z J y a)
    (u : Bool) (hu : ∀ a ∈ S, block n a = [u])
    (ht : (∑ c ∈ S.image (Prefix.cut n), pay A r (i+1) n c) ≤
      slots A r (i+1) (nextZ i k Z [u]) J) :
    (∑ a ∈ S, pay A r i (1+n) a * pool A r (coin y) i 1 k Z J) ≤
      2^1 * (qprod (coin y) [u] * slots A r (i+1) (nextZ i k Z [u]) J) *
        slots A r i Z J * fee A r i n k Z J y u := by
  have hinj : Set.InjOn (Prefix.cut n) (↑S : Set Item) :=
    fun a ha c hc => cut_inj (hu a ha) (hu c hc)
  rw [sum_image hinj] at ht
  have hp := qprod_pos (coin_pos hy) [u]
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hp.le)
      (show (0:ℝ) ≤ 2^1 by positivity)) (slots_nonneg A r i Z J))
        (fee_nonneg A r i n k Z J hy u)
  refine le_trans ?_ h'
  rw [mul_sum,mul_sum,sum_mul,sum_mul]
  exact le_of_eq (sum_congr rfl fun a ha => branch (h a ha) (hu a ha))

private theorem balance (A : Finset ℕ) (r : ℕ → ℕ) (i n k Z J y : ℕ) :
    (∑ u ∈ words 1, 2^1 * (qprod (coin y) u * slots A r (i+1) (nextZ i k Z u) J) *
      slots A r i Z J * fee A r i n k Z J y (u.headD false)) =
      slots A r i Z J * pool A r (coin y) i 1 k Z J := by
  have hp := adj_sum n (seats A r i k Z J) (coin y) (ahead A r i k Z J y)
  unfold seats at hp
  rw [pool,show words 1 = {[false],[true]} by decide +kernel]
  simp [fee,qprod]
  unfold seats
  rw [← hp]
  ring

theorem budget (h : ∀ a ∈ S, Slice A r i n k Z J y a) :
    (∑ a ∈ S, pay A r i n a) ≤ slots A r i Z J := by
  induction n generalizing i k Z y S with
  | zero => exact leaf h
  | succ n ih =>
    rw [Nat.add_comm n 1] at h ⊢
    rcases S.eq_empty_or_nonempty with he|⟨a,ha⟩
    · rw [he,sum_empty]
      exact slots_nonneg _ _ _ _ _
    have hy := (h a ha).end_unit
    have hp := (h a ha).toNode.pool_pos (by decide) (coin_pos hy)
    have hm : ∀ c ∈ S, block n c ∈ words 1 :=
      fun c hc => (mem_words _ _).mpr (h c hc).toNode.length_block
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [sum_mul,← balance A r i n k Z J y]
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_le_sum ?_
    intro u hu
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp ((mem_words _ _).mp hu)
    refine combine hy (fun c hc => h c (mem_filter.mp hc).1) e
      (fun _ hc => (mem_filter.mp hc).2) ?_
    refine ih (k:=k-rank [e]) (y:=undo y e) ?_
    intro c hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    obtain ⟨hb',he'⟩ := mem_filter.mp hb
    exact (h b hb').trim he'

#print axioms budget

end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
