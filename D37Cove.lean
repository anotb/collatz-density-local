module
public import D37CoveBase
public import D37Hinge

/-! The centered prefix bound and its telescoping application. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Cove
open Finset Real
open CollatzLocal.Narrow.DensityRoute.Port.Pass (Move digit pot rem raised)

theorem local_center {F G : ℕ → ℝ} {n : ℕ} {γ β : ℝ} (cv : Curve F G n γ β) :
    Local F G n γ β := by
  intro s A D p q P H hs hp hq hP hH hm ht
  exact Hinge.centered (s:=s) (n:=n) (A:=A) (B:=D) (F:=F) (G:=G) (u:=p) (v:=q) hp hq hP hH hm ht cv.slope cv.unit cv.fee cv.zero
    (fun j hj => cv.pos j (hj.trans_le hs))
    (fun i j hi hj => cv.dec i j hi (hj.trans_le hs))
    cv.zero'
    (fun i j hi hj => cv.dec' i j hi (hj.trans_le hs))
    (fun j hj hj' => cv.support j hj (hj'.trans hs))

theorem step {L C E B : Finset ℤ} {a b : ℕ} {F G : ℕ → ℝ} {γ β R : ℝ}
    (hL : L.Nonempty) (hab : a ≤ b) (hc : L.image (rem b) ⊆ C.image (rem b))
    (cv : Curve F G (b-a) γ β) (many : Move L C E a b F) (single : Move L L B a b G)
    (bound : (B.card : ℝ) ≤ R * L.card) :
    γ * (∑ i ∈ Ico a b, digit L i) ≤ pot L E a - pot L C b + β * (R - 1) :=
  step_of_local hL hab hc cv (local_center cv) many single bound

theorem passage {L E : Finset ℤ} {δ : ℝ} {m t : ℕ} {α : Type}
    {lo hi : α → ℕ} {rate fee : α → ℝ} {ps : List α}
    (hL : L.Nonempty) (hδ : 0 ≤ δ) (r : Trip L m lo hi rate fee ps t E) :
    (ps.map (fun j => rate j * ∑ i ∈ Ico (lo j) (hi j), raised L δ i)).sum ≤
      (log (E.card : ℝ) - log (L.card : ℝ)) / log 2 + δ + (ps.map fee).sum :=
  passage_of_local local_center hL hδ r

#print axioms local_center
#print axioms step
#print axioms passage

end CollatzLocal.Narrow.DensityRoute.Port.Cove
end
end
