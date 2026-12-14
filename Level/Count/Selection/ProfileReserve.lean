module

public import Level.Count.Selection.ProfileGeometry
public import Level.Count.Selection.ProfileRule
import Mathlib.Tactic.Linarith

/-!
# Carrying unspent potential through a sequence of cuts

At each cut the last step can consume another 1414 thousandths of
a mark. The earlier windows take priority. Once the first late
potential is spent, no more early rows can arrive, so the unspent
late potential then equals the entire remaining score.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

open Finset LiftReplay

variable {g : ℕ} {A Q E L : ℕ → ℕ} {W : ℕ → ℝ}

/-- The amount consumed by a sequence of moves, with one debit per cut. -/
theorem running_price
    (h : ∀ i, 1 ≤ i → i ≤ g →
      (↑(Q (i - 1) + A i) : ℝ) ≤ (Q i : ℝ) + W i + 1414) :
    (prefixTotal A g : ℝ) ≤ (Q g : ℝ) + (∑ i ∈ range g, W (i + 1)) + ↑(1414 * g : ℕ) := by
  induction g with
  | zero => simp [prefixTotal]
  | succ g ih =>
    have hp := ih (fun i hi hi' => h i hi (by omega))
    have hs := h (g + 1) (by omega) le_rfl
    have hfee : (↑(1414 * (g + 1) : ℕ) : ℝ) = ↑(1414 * g : ℕ) + 1414 := by
      rw [Nat.mul_succ,Nat.cast_add,Nat.cast_ofNat]
    rw [prefixTotal,sum_range_succ,Nat.cast_add,hfee]
    rw [Nat.add_sub_cancel,Nat.cast_add] at hs
    linarith only [hp,hs]

theorem next_affordable
    (h : ∀ i, 1 ≤ i → i ≤ g →
      (↑(Q (i - 1) + A i) : ℝ) ≤ (Q i : ℝ) + W i + 1414)
    (hneed : (∑ i ∈ range (g + 1), W (i + 1)) + (↑(1414 * g : ℕ) : ℝ) ≤
      (prefixTotal A (g + 1) : ℝ)) :
    W (g + 1) ≤ (↑(Q g + A (g + 1)) : ℝ) := by
  rw [prefixTotal,sum_range_succ,Nat.cast_add] at hneed
  rw [Nat.cast_add]
  linarith only [running_price h,hneed]

variable {a : Layout} {p : Profile} {late : ℕ → ℕ} {y : ℝ}

def Layout.earlyGain (a : Layout) (late : ℕ → ℕ) (i : ℕ) := radius (a.keep i - late i) a.cap

def lateGain (p : Profile) (late : ℕ → ℕ) (i : ℕ) := radius (late i) (ordinary p)

private theorem zero_total (hz : ∀ i, 1 ≤ i → i ≤ g → A i = 0) :
    prefixTotal A g = 0 := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [prefixTotal,ih (fun i hi hi' => hz i hi (by omega)),hz _ (by omega) le_rfl]

theorem late_or_early_empty (ho : a.ordered late) (he : E 0 = 0) (hl : L 0 = 0)
    (hg : g ≤ a.groups)
    (h : ∀ i, 1 ≤ i → i ≤ g →
      E i ≤ E (i - 1) + a.earlyGain late i ∧
      L i ≤ L (i - 1) + lateGain p late i ∧
      (L i < L (i - 1) + lateGain p late i → E i = 0)) :
    L g ≤ prefixTotal (lateGain p late) g ∧
      (E g = 0 ∨ L g = prefixTotal (lateGain p late) g) := by
  induction g with
  | zero => exact ⟨hl.le,.inl he⟩
  | succ g ih =>
    obtain ⟨hl',ih⟩ := ih (by omega) (fun i hi hi' => h i hi (by omega))
    obtain ⟨hE,hL,hcut⟩ := h (g + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hE hL hcut
    rw [prefixTotal]
    refine ⟨by omega,?_⟩
    by_cases hlt : L (g + 1) < L g + lateGain p late (g + 1)
    · exact .inl (hcut hlt)
    by_cases hz : L g = prefixTotal (lateGain p late) g
    · exact .inr (by omega)
    have he' : E g = 0 := ih.resolve_right hz
    have hlate : late (g + 1) = a.keep (g + 1) := by
      by_contra hn
      have hzero : prefixTotal (lateGain p late) g = 0 := by
        apply zero_total
        intro i hi hi'
        have hei : late i = 0 :=
          Nat.eq_zero_of_not_pos fun hp => hn (ho.2 i (g + 1) hi (by omega) hg hp)
        simp [lateGain,hei]
      omega
    have hearly : a.earlyGain late (g + 1) = 0 := by simp [Layout.earlyGain,hlate]
    exact .inl (by omega)

theorem ordered_reserve (ho : a.ordered late) (he : E 0 = 0) (hl : L 0 = 0)
    (h : ∀ i, 1 ≤ i → i ≤ a.groups →
      E i ≤ E (i - 1) + a.earlyGain late i ∧
      L i ≤ L (i - 1) + lateGain p late i ∧
      (L i < L (i - 1) + lateGain p late i → E i = 0) ∧
      (↑(E (i - 1) + L (i - 1) + a.earlyGain late i + lateGain p late i) : ℝ)
        ≤ (↑(E i + L i) : ℝ) + W i + 1414)
    (hr : y ≤ (a.reserve p late : ℝ))
    (hfull : (∑ i ∈ range a.groups, W (i + 1)) + y + (↑(1414 * a.groups : ℕ) : ℝ) ≤
      (a.budget p late a.groups : ℝ)) :
    y ≤ (L a.groups : ℝ) := by
  have hd := (late_or_early_empty (p := p) ho he hl le_rfl (fun i hi hi' => by
    obtain ⟨h₁,h₂,h₃,_⟩ := h i hi hi'
    exact ⟨h₁,h₂,h₃⟩)).2
  rcases hd with hzero|hfull'
  · have hp : (a.budget p late a.groups : ℝ) ≤ (↑(E a.groups + L a.groups) : ℝ) +
        (∑ i ∈ range a.groups, W (i + 1)) + (↑(1414 * a.groups : ℕ) : ℝ) := by
      apply running_price (A := fun i => lateGain p late i + a.earlyGain late i)
        (Q := fun i => E i + L i)
      intro i hi hi'
      rw [Nat.add_comm (lateGain p late i), ← Nat.add_assoc]
      exact (h i hi hi').2.2.2
    rw [hzero,zero_add] at hp
    linarith only [hp,hfull]
  rw [hfull']
  exact hr

end CollatzLocal.Narrow.Gauss
end
