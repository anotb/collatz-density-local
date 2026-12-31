module
public import D37PaceCore
public import D37SummitRule

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Slim
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Lite (Witness Valid Law Advance Coarse)
open Ladder (Entry Ready)
open Finset
open Trim (Encoded)
open Summit (Cell advance SourceCell stairs first_cell)
variable {G : Finset ℕ} {k i n : ℕ} {w p : ℕ → ℕ}
def Geometry : Prop := ∀ i : ℕ, 1 ≤ i → i ≤ 269 → Encoded (profile i)

theorem laws (geo : Geometry) (G : Finset ℕ) (q : ℕ) :
    ∀ t < 512, Law (Cell G q) q (profile t) := by
  intro t ht
  refine Summit.law ?_ (Lite.proper_of_legal (legal_profile ht)) G q
  obtain ⟨i,hi,hi',he⟩ := profile_range t
  rw [he]
  exact geo i hi hi'


theorem run {s : Witness} (hr : Ready w p k s n) (hs : s.profile = profile)
    (h : Entry w p k G) (hm : Geometry) : Valid (Cell G 1560) (s.fine n) := by
  have hc (i : ℕ) (_hi : i < k) : Advance (SourceCell w G i) :=
    advance (Coarse G 340 (w i)) 340
  have hh (i : ℕ) (hi : i < k) (j : ℕ) (hj : j ≤ s.top i) :
      Valid (SourceCell w G i) (s.coarse i j) :=
    sheet_sound hr hs hi (hc _ hi) (laws hm _ 340) (first_cell hr h hi) hj
  exact fine_sound hr hs (advance G 1560) hc (laws hm G 1560) hh
    (stairs hr.terminal G) (Nat.le_refl n)



#print axioms laws
#print axioms run
end CollatzLocal.Narrow.DensityRoute.Port.Slim
end
