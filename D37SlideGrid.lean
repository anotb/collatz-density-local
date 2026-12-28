module
public import D37SlidePrice
public import D37NoiseUnit

/-! The first six hundred remaining bits vary with the band and with
the clock. Check the width separately for each one. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open Finset _root_.CollatzLocal _root_.CollatzLocal.Narrow.Slide
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 6000

def reserve (r : ℕ) (k : Fin 8) : ℕ := (Calendar.first k).low - mesh (r+1)

theorem grid_width : ∀ r < 62, 46 ≤ r → ∀ k : Fin 8,
    mesh (r+1) ≤ (Calendar.first k).low ∧
    Width (SlideRaw.depth r k.val) (reserve r k) := by
  unfold Width
  decide +kernel

theorem grid_raw : ∀ r < 62, 46 ≤ r → SlideRaw.left r = mesh r ∧
    0 < bound (r+1) ∧ 1000*(3*2^65*3^(mesh (r+1)))*bound (r+1) ≤
       SlideRaw.ceiling r * 2^(616+stop (r+1)) := by decide +kernel

theorem grid_height {r : ℕ} (hl : 46 ≤ r) (hr : r < 62) :
    0 < heightAt (r+1) ∧ heightAt (r+1) ≤ (SlideRaw.ceiling r:ℝ)/1000 := by
  obtain ⟨_,hp,hc⟩ := grid_raw r hr hl
  unfold heightAt rate
  refine ⟨by positivity,?_⟩
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (1000:ℝ),← mul_assoc]
  exact_mod_cast hc

theorem tokens_eq (r d : ℕ) :
    (SlideRaw.total r d:ℝ) =
    ∑ k : Fin 8, (SlideRaw.token (min d (SlideRaw.depth r k.val)):ℝ) := by
  rw [Fin.sum_univ_eight,SlideRaw.total]
  simp only [Nat.cast_add]
  rfl

#print axioms grid_width
#print axioms grid_height
#print axioms tokens_eq
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
