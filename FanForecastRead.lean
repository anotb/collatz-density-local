module
public import FanForecastStep
import Mathlib.Tactic.Positivity

/-!
# A single guess at every date

The next-letter normalization is constant at the child. It may be
carried as a credit even when the following step uses its own forecast.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Forecast
open Finset Prefix
set_option maxHeartbeats 1500000

variable {A : Finset ℕ} {r : ℕ → ℕ} {Q : Bool → ℝ}
  {s i n k Z J : ℕ} {S : Finset Item}

private theorem weighted (hQ : ∀ e, 0 < Q e) (h : ∀ a ∈ S, Node A r i n k Z J a)
    (hb : (∑ a ∈ S, value A r Q s i n a) ≤ slots A r i Z J) :
    (∑ a ∈ S, value A r Q s i n a * credit A r Q a.1 s i n a.2) ≤
      branch A r Q s i n k Z J := by
  have hp : 0 ≤ branch A r Q s i n k Z J := branch_nonneg hQ
  rcases S.eq_empty_or_nonempty with he|⟨a,ha⟩
  · rw [he,sum_empty]
    exact hp
  apply (mul_le_mul_iff_left₀ (h a ha).slots_pos).mp
  calc
    _ = (∑ c ∈ S, value A r Q s i n c) * branch A r Q s i n k Z J := by
      rw [sum_mul,sum_mul]
      refine sum_congr rfl ?_
      intro c hc
      rw [mul_assoc,← branch_eq (h c hc)]
    _ ≤ _ := by rw [mul_comm (branch _ _ _ _ _ _ _ _ _)]; exact mul_le_mul_of_nonneg_right hb hp

private theorem combine (hQ : ∀ e, 0 < Q e)
    (h : ∀ a ∈ S, Node A r i (n+1) k Z J a) (u : List Bool)
    (hu : ∀ a ∈ S, block n a = u)
    (ht : (∑ c ∈ S.image (cut n), value A r Q s (i+1) n c) ≤
      slots A r (i+1) (nextZ i k Z u) J) :
    (∑ a ∈ S, value A r Q s i (n+1) a * reserve A r Q s i n k Z J) ≤
      2 * (qprod Q u * branch A r Q s (i+1) n (k-rank u) (nextZ i k Z u) J) *
        slots A r i Z J := by
  have hinj : Set.InjOn (cut n) (↑S : Set Item) :=
    fun a ha c hc => cut_inj (hu a ha) (hu c hc)
  have hchild : ∀ c ∈ S.image (cut n),
      Node A r (i+1) n (k-rank u) (nextZ i k Z u) J c := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    have hn : Node A r i (1+n) k Z J x := by rw [Nat.add_comm]; exact h _ hx
    exact hn.trim (hu _ hx)
  have hwt := weighted hQ hchild ht
  rw [sum_image hinj] at hwt
  have h' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwt (qprod_pos hQ u).le)
      (show (0:ℝ) ≤ 2 by positivity)) (slots_nonneg A r i Z J)
  refine le_trans ?_ h'
  rw [mul_sum,mul_sum,sum_mul]
  exact le_of_eq (sum_congr rfl fun a ha => reweight (h a ha) hQ (hu a ha))

theorem budget (inj : ∀ x ∈ A, ∀ y ∈ A, r x = r y → x=y) (hQ : ∀ e, 0 < Q e)
    (h : ∀ a ∈ S, Node A r i n k Z J a) :
    (∑ a ∈ S, value A r Q s i n a) ≤ slots A r i Z J := by
  induction n generalizing i k Z S with
  | zero =>
    have hb := Prefix.budget (ds:=[]) inj hQ (by simp) h
    simpa only [Prefix.value,List.sum_nil,denom,value,den] using hb
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with he|⟨a,ha⟩
    · rw [he,sum_empty]
      exact slots_nonneg _ _ _ _ _
    have h' : ∀ c ∈ S, Node A r i (1+n) k Z J c := by rw [Nat.add_comm]; exact h
    have hp := reserve_pos (s:=s) (h a ha) hQ
    have hm : ∀ c ∈ S, block n c ∈ words 1 :=
      fun c hc => (mem_words _ _).mpr (h' c hc).length_block
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [sum_mul]
    calc
      _ = ∑ u ∈ words 1, ∑ c ∈ S with block n c = u,
          value A r Q s i (n+1) c * reserve A r Q s i n k Z J :=
        (sum_fiberwise_of_maps_to hm _).symm
      _ ≤ ∑ u ∈ words 1, 2 * (qprod Q u *
          branch A r Q s (i+1) n (k-rank u) (nextZ i k Z u) J) * slots A r i Z J := by
        refine sum_le_sum ?_
        intro u _
        refine combine hQ (fun c hc => h c (mem_filter.mp hc).1) u
          (fun _ hc => (mem_filter.mp hc).2) ?_
        refine ih (k:=k-rank u) ?_
        intro c hc
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
        obtain ⟨hx',hu⟩ := mem_filter.mp hx
        exact (h' x hx').trim hu
      _ = _ := by rw [← sum_mul, ← mul_sum, reserve_sum, mul_comm]

#print axioms budget
end CollatzLocal.TritCube.Path.Fan.Forecast
end
end
