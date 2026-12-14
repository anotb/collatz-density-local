module

public import Level.Count.Comparison.CompactLow
public import Level.Count.Lift.LiftGroup

/-!
# Closing the released groups of a lower window

Group i+1 receives one copy of its label for each of its rows.  The
release at x i supplies the common binary shift, and the layout bound
pays for the header within the duration attached to that label.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay
open Finset Gauss

variable {p : Profile} {a : Layout} {j x y e t cap V : ℕ}
  {f : ℕ → ℕ} {s : Family f cap}

private theorem before_end (ha : Gauss.Fits p j a) {i g : ℕ} (hi : i ≤ g) (hg : g ≤ a.groups) :
    a.x i ≤ a.x g := by
  induction g with
  | zero => rw [show i = 0 by omega]
  | succ g ih =>
    by_cases he : i = g + 1
    · rw [he]
    have h := (ha.group (g + 1) (by omega) hg).1
    rw [Nat.add_sub_cancel] at h
    exact (ih (by omega) (by omega)).trans h.le

private theorem duration_at_release (hr : Regular p) (ha : Gauss.Fits p j a)
    (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    {i : ℕ} (hi : i < a.groups) :
    p.width + e ≤ p.duration (i + 1) + a.x i := by
  have hg := (ha.group (i + 1) (by omega) hi).2.2
  rw [Nat.add_sub_cancel] at hg
  have hw : lowWidth p + highWidth p = p.width := Nat.sub_add_cancel hr.width.le
  unfold Profile.duration
  rcases Nat.eq_zero_or_pos p.wide with hz | hz
  · simp only [highWidth, ite_eq_left hz] at hw
    rw [ite_eq_left hz] at he
    omega
  · simp only [highWidth, ite_eq_right hz.ne'] at hw
    rw [ite_eq_right hz.ne'] at he
    omega

theorem Family.Drew.close (h : Family.Drew p.steps a.x a.groups t s V)
    (hr : Regular p) (ha : Gauss.Fits p j a) (hx : ¬3 ∣ x)
    (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    (hc : Closing p cap t) (ht : a.x a.groups ≤ t) :
    ∃ H, Readings p.steps x y (p.width + e) p.duration (labels a.groups f) H ∧
      H ≡ V [MOD 2 ^ t] ∧ H ≤ (labels a.groups f).length * (period p * lowAllowance p) := by
  obtain ⟨_, Z, hz, hV⟩ := h
  have aux (g : ℕ) (hg : g ≤ a.groups) :
      ∃ H, Readings p.steps x y (p.width + e) p.duration (labels g f) H ∧
        H ≡ ∑ i ∈ range g, 2 ^ a.x i * Z i [MOD 2 ^ t] ∧
        H ≤ (labels g f).length * (period p * lowAllowance p) := by
    induction g with
    | zero =>
      rw [show labels 0 f = [] by simp [labels]]
      exact ⟨0, .nil, by simp [Nat.ModEq], by simp⟩
    | succ i ih =>
      obtain ⟨H, hH, hm, hb⟩ := ih (by omega)
      have hi : i < a.groups := hg
      have hx' : a.x i ≤ t := (before_end ha hi.le le_rfl).trans ht
      let slots := List.replicate (f (i + 1)) (i + 1)
      have hlen : slots.length = f (i + 1) := List.length_replicate
      have hbudget (l : ℕ) (hl : l ∈ slots) : p.width + e ≤ p.duration l + a.x i := by
        rw [(List.mem_replicate.mp hl).2]
        exact duration_at_release hr ha he hi
      have hmarks (u : Fin (f (i + 1))) : cap - (s i).left u ≤ cap := Nat.sub_le _ _
      obtain ⟨K, hK, hk, hu⟩ := close_low (b := a.x i) (y := y) hr hx he hc
        (Nat.sub_add_cancel hx') slots hlen hbudget hmarks (hz i hi)
      rw [labels_succ, sum_range_succ]
      refine ⟨H + K, hH.append hK, hm.add hk, ?_⟩
      rw [List.length_append, List.length_replicate, Nat.add_mul]
      exact Nat.add_le_add hb hu
  obtain ⟨H, hH, hm, hb⟩ := aux a.groups le_rfl
  rw [hV] at hm
  exact ⟨H, hH, hm, hb⟩

end CollatzLocal.Narrow.LiftReplay
end
