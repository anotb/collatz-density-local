module
public import FanTideReadStep
import Mathlib.Tactic.Positivity

/-! The common five-trit destination selects one forward law for both guesses.
After cutting a letter the new destination residue is determined again. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Read
open Finset Prefix Predict
set_option maxHeartbeats 1600000

variable {A : Finset ℕ} {r : ℕ → ℕ} {i n k Z J y : ℕ} {S : Finset Item}

private theorem leaf (h : ∀ a ∈ S, Slice A r i 0 k Z J y a) :
    (∑ a ∈ S, amount A r i 0 a) ≤ slots A r i Z J := by
  have hn (a : Item) (ha : a ∈ S) : a.2 = [] := List.length_eq_zero_iff.mp (h a ha).len
  have hc : S.card ≤ (cohort A r i (pin i Z J)).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro a ha
      exact mem_filter.mpr ⟨(h a ha).mem,(pin_code (h a ha).eqn).symm⟩
    · intro a ha b hb he
      exact Prod.ext he ((hn a ha).trans (hn b hb).symm)
  have hv (a : Item) (ha : a ∈ S) : amount A r i 0 a = 1 := by
    simp [amount,hn a ha,edgeProduct,den]
  rw [sum_congr rfl hv,sum_const,nsmul_eq_mul,mul_one,slots]
  exact_mod_cast hc

private theorem combine (hy : y % 3 ≠ 0) (h : ∀ a ∈ S, Slice A r i (1+n) k Z J y a)
    (u : List Bool) (hu : ∀ a ∈ S, block n a = u)
    (ht : (∑ c ∈ S.image (cut n), amount A r (i+1) n c) ≤
      slots A r (i+1) (nextZ i k Z u) J) :
    (∑ a ∈ S, amount A r i (1+n) a * pool A r (coin y) i 1 k Z J) ≤
      2^1 * (qprod (coin y) u * slots A r (i+1) (nextZ i k Z u) J) *
        slots A r i Z J := by
  have hinj : Set.InjOn (cut n) (↑S : Set Item) :=
    fun a ha c hc => cut_inj (hu a ha) (hu c hc)
  rw [sum_image hinj] at ht
  have hp := qprod_pos (coin_pos hy) u
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hp.le)
      (show (0:ℝ) ≤ 2^1 by positivity)) (slots_nonneg A r i Z J)
  refine le_trans ?_ h'
  rw [mul_sum,mul_sum,sum_mul]
  exact le_of_eq (sum_congr rfl fun a ha => reweight (h a ha) (hu a ha))

theorem budget (h : ∀ a ∈ S, Slice A r i n k Z J y a) :
    (∑ a ∈ S, amount A r i n a) ≤ slots A r i Z J := by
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
    rw [sum_mul]
    calc
      _ = ∑ u ∈ words 1, ∑ c ∈ S with block n c = u,
          amount A r i (1+n) c * pool A r (coin y) i 1 k Z J :=
        (sum_fiberwise_of_maps_to hm _).symm
      _ ≤ ∑ u ∈ words 1, 2^1 * (qprod (coin y) u * slots A r (i+1) (nextZ i k Z u) J) *
          slots A r i Z J := by
        refine sum_le_sum ?_
        intro u hu
        refine combine hy (fun c hc => h c (mem_filter.mp hc).1) u
          (fun _ hc => (mem_filter.mp hc).2) ?_
        obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp ((mem_words _ _).mp hu)
        refine ih (k:=k-rank [e]) (y:=undo y e) ?_
        intro c hc
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
        obtain ⟨hb',he'⟩ := mem_filter.mp hb
        exact (h b hb').trim he'
      _ = _ := by rw [← sum_mul, ← mul_sum, pool, mul_comm]

#print axioms budget
end CollatzLocal.TritCube.Path.Fan.Tide.Read
end
end
