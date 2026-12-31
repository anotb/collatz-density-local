module
public import D37FoothillCount
public import D37PaceEntrance

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Slim
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open _root_.CollatzLocal.Five _root_.CollatzLocal.Fold.Header

theorem variance : Seed.Noise Seed.Fluctuation.Slope.relaxed :=
  Seed.Fluctuation.Slope.noise Seed.Fluctuation.Pool.budget_four Seed.Fluctuation.Pool.accepted

theorem full (src : Source.Contact.Secondary.Table)
    (c : ∀ E, Stage.Comparisons (Stage.Target E))
    (g : Geometry) {T : ℕ} (hl : 74 ≤ T) (hh : T ≤ 16350) (hf : Full T 50 87)
    {N : ℕ} (hn : 4 ≤ N) :
    N ≤ 2^(49225+T) * (clockBand N).card := by
  rw [show 49225+T=37618+(11607+T) by omega]
  exact Foothill.count (p:=11607+T) (RidgeCount.transfer src) c
    (Summit.opening (uniform g variance hf) (by decide) (by omega)) (by omega) (by omega) hn

#print axioms variance
#print axioms full
end CollatzLocal.Narrow.DensityRoute.Port.Slim
end
