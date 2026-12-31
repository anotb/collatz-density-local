module
public import D37DeltaOctList
import Mathlib.Tactic.Linarith

/-! The two outer halves of a normalized eight-label list. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Six
open Finset
set_option maxHeartbeats 3000000

def up (t : ℕ → ℝ) := (range 8).filter (fun i => 1/2 < t i)
def down (t : ℕ → ℝ) := (range 8).filter (fun i => t i < -(1/2))

def Counts (t : ℕ → ℝ) : Prop :=
  1 ≤ (up t).card ∧ 1 ≤ (down t).card ∧ (up t).card ≤ 4 ∧ (down t).card ≤ 4 ∧
    (2 ≤ (up t).card → 2 ≤ (down t).card → (up t).card = 2 ∧ (down t).card = 2)

theorem Counts.neg {t : ℕ → ℝ} (hc : Counts t) :
    Counts (fun i => -(t i)) := by
  have e : up (fun i => -(t i)) = down t := by
    unfold up down
    ext i
    simp only [mem_filter]
    exact and_congr_right (fun _ => by constructor <;> intro h <;> linarith only [h])
  have f : down (fun i => -(t i)) = up t := by
    unfold up down
    ext i
    simp only [mem_filter,neg_lt_neg_iff]
  unfold Counts
  rw [e,f]
  obtain ⟨a,b,c,d,h⟩ := hc
  exact ⟨b,a,d,c,fun x y => (h y x).symm⟩

private theorem one : ∀ i < 8,
    ((range 8).filter (fun j => 1 < small (delta i j))).card ≤ 4 ∧
    ((range 8).filter (fun j => 1 < small (delta j i))).card ≤ 4 := by
  decide +kernel

private theorem two : ∀ i < 8, ∀ j < 8, i ≠ j →
    ((range 8).filter (fun k => 1 < small (delta i k) ∧ 1 < small (delta j k))).card ≤ 2 ∧
    ((range 8).filter (fun k => 1 < small (delta k i) ∧ 1 < small (delta k j))).card ≤ 2 := by
  decide +kernel

theorem counts {a : ℝ} (ha : 1/2 < a) (t : ℕ → ℝ)
    (hmin : ∃ i < 8, t i = -a) (hmax : ∃ i < 8, t i = a)
    (hd : ∀ i < 8, ∀ j < 8, t i-t j ≤ (small (delta i j) : ℝ)) :
    Counts t := by
  obtain ⟨i,hi,hmi⟩ := hmin
  obtain ⟨j,hj,hmj⟩ := hmax
  have hl : i ∈ down t := mem_filter.mpr ⟨mem_range.mpr hi, by linarith only [ha,hmi]⟩
  have hh : j ∈ up t := mem_filter.mpr ⟨mem_range.mpr hj, by linarith only [ha,hmj]⟩
  have edge {x y : ℕ} (hx : x ∈ up t) (hy : y ∈ down t) : 1 < small (delta x y) := by
    obtain ⟨h,e⟩ := mem_filter.mp hx
    obtain ⟨k,f⟩ := mem_filter.mp hy
    have g := hd x (mem_range.mp h) y (mem_range.mp k)
    exact_mod_cast (show 1 < (small (delta x y) : ℝ) by linarith only [e,f,g])
  refine ⟨card_pos.mpr ⟨j,hh⟩,card_pos.mpr ⟨i,hl⟩,?_,?_,?_⟩
  · apply le_trans _ (one i hi).2
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1,edge hk hl⟩
  · apply le_trans _ (one j hj).1
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1,edge hh hk⟩
  · intro hp hn
    obtain ⟨r,hr,s,hs,hrs⟩ := one_lt_card.mp (show 1 < (up t).card from hp)
    obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < (down t).card from hn)
    have e := (two r (mem_range.mp (mem_filter.mp hr).1) s
      (mem_range.mp (mem_filter.mp hs).1) hrs).1
    have f := (two u (mem_range.mp (mem_filter.mp hu).1) v
      (mem_range.mp (mem_filter.mp hv).1) huv).2
    constructor
    · refine le_antisymm (le_trans (card_le_card ?_) f) hp
      intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1,edge hk hu,edge hk hv⟩
    · refine le_antisymm (le_trans (card_le_card ?_) e) hn
      intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1,edge hr hk,edge hs hk⟩

#print axioms counts
#print axioms Counts.neg
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Six
end
end
