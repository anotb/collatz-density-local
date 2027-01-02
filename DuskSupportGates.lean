module
public import D37DeltaIceHailSetup
public import DuskSupportRates

/-! The same 34 schedules, with initial quotas rounded up to account
for incomplete coverage in each unit digit. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.DuskSupport
open Orchard Hail
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000


open IceSplit
open Ladder (widths tangent)
open Seed.Fluctuation.Slope (relaxed)


private theorem down {w p q : ℕ} (h : CoarseResult w q) (hp : p ≤ q) :
    CoarseResult w p := by
  obtain ⟨A,ha,hA⟩ := h
  exact ⟨A,(Nat.mul_le_mul_left _ hp).trans ha,hA⟩

private def row (w : ℕ → ℕ) (v u q i : ℕ) : Prop :=
  w i = widths i ∨ (w i = u ∧ ask i ≤ q) ∨
    (0 < v ∧ room (tangent i) (w i) (ask i) v q)
private instance (w : ℕ → ℕ) (v u q i : ℕ) : Decidable (row w v u q i) := by
  unfold row
  infer_instance

private theorem pick {w : ℕ → ℕ} {v u q : ℕ} (hw : Seed.Noise relaxed)
    (prev : 0 < v → ¬CoarseResult v q)
    (hit : CoarseResult u q)
    (rows : ∀ i < 18, row w v u q i) : Count w := by
  intro i hi
  rcases rows i hi with same | ⟨eq,le⟩ | ⟨pos,hn⟩
  · rw [same]
    exact coarse hw i hi
  · rw [eq]
    exact down hit le
  · exact (eitherOffer hw hi hn).resolve_right (prev pos)

private theorem last {w : ℕ → ℕ} {v : ℕ} (hw : Seed.Noise relaxed)
    (prev : ¬CoarseResult v (quote 700000)) (rows : ∀ i < 18,
      w i = widths i ∨ room (tangent i) (w i) (ask i) v (quote 700000)) :
    Count w := by
  intro i hi
  rcases rows i hi with same | hn
  · rw [same]
    exact coarse hw i hi
  · exact (eitherOffer hw hi hn).resolve_right prev

def Choice (ws : List (ℕ → ℕ)) : Prop :=
  ∃ w ∈ ws, w 18 = 8192 ∧ Count w
def Better : Prop :=
  ∃ w ∈ high, w 18 = 8192 ∧ Count w ∧ CoarseResult (w 17) (quote 700000)

theorem regular (hw : Seed.Noise relaxed) : Choice cold := by
  by_cases h10 : CoarseResult 10 (ask 17)
  · exact ⟨c0,List.mem_cons_self,by decide +kernel,
      pick (v:=0) hw (by omega) h10 (by decide +kernel)⟩
  by_cases h11 : CoarseResult 11 (ask 17)
  · exact ⟨c1,List.mem_cons_of_mem _ (List.mem_cons_self),by decide +kernel,
      pick (v:=10) hw (fun _ => h10) h11 (by decide +kernel)⟩
  by_cases h12 : CoarseResult 12 (ask 17)
  · exact ⟨c2,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)),by decide +kernel,
      pick (v:=11) hw (fun _ => h11) h12 (by decide +kernel)⟩
  by_cases h13 : CoarseResult 13 (ask 17)
  · exact ⟨c3,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))),by decide +kernel,
      pick (v:=12) hw (fun _ => h12) h13 (by decide +kernel)⟩
  by_cases h14 : CoarseResult 14 (ask 17)
  · exact ⟨c4,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))),by decide +kernel,
      pick (v:=13) hw (fun _ => h13) h14 (by decide +kernel)⟩
  by_cases h15 : CoarseResult 15 (ask 17)
  · exact ⟨c5,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))),by decide +kernel,
      pick (v:=14) hw (fun _ => h14) h15 (by decide +kernel)⟩
  by_cases h16 : CoarseResult 16 (ask 17)
  · exact ⟨c6,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))),by decide +kernel,
      pick (v:=15) hw (fun _ => h15) h16 (by decide +kernel)⟩
  by_cases h17 : CoarseResult 17 (ask 17)
  · exact ⟨c7,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))),by decide +kernel,
      pick (v:=16) hw (fun _ => h16) h17 (by decide +kernel)⟩
  by_cases h18 : CoarseResult 18 (ask 17)
  · exact ⟨c8,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))),by decide +kernel,
      pick (v:=17) hw (fun _ => h17) h18 (by decide +kernel)⟩
  by_cases h20 : CoarseResult 20 (ask 17)
  · exact ⟨c9,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))),by decide +kernel,
      pick (v:=18) hw (fun _ => h18) h20 (by decide +kernel)⟩
  by_cases h24 : CoarseResult 24 (ask 17)
  · exact ⟨c10,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))),by decide +kernel,
      pick (v:=20) hw (fun _ => h20) h24 (by decide +kernel)⟩
  by_cases h28 : CoarseResult 28 (ask 17)
  · exact ⟨c11,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))),by decide +kernel,
      pick (v:=24) hw (fun _ => h24) h28 (by decide +kernel)⟩
  by_cases h33 : CoarseResult 33 (ask 17)
  · exact ⟨c12,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))),by decide +kernel,
      pick (v:=28) hw (fun _ => h28) h33 (by decide +kernel)⟩
  by_cases h35 : CoarseResult 35 (ask 17)
  · exact ⟨c13,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))),by decide +kernel,
      pick (v:=33) hw (fun _ => h33) h35 (by decide +kernel)⟩
  by_cases h40 : CoarseResult 40 (ask 17)
  · exact ⟨c14,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))),by decide +kernel,
      pick (v:=35) hw (fun _ => h35) h40 (by decide +kernel)⟩
  by_cases h45 : CoarseResult 45 (ask 17)
  · exact ⟨c15,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))),by decide +kernel,
      pick (v:=40) hw (fun _ => h40) h45 (by decide +kernel)⟩
  by_cases h55 : CoarseResult 55 (ask 17)
  · exact ⟨c16,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))),by decide +kernel,
      pick (v:=45) hw (fun _ => h45) h55 (by decide +kernel)⟩
  by_cases h80 : CoarseResult 80 (ask 17)
  · exact ⟨c17,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))),by decide +kernel,
      pick (v:=55) hw (fun _ => h55) h80 (by decide +kernel)⟩
  by_cases h150 : CoarseResult 150 (ask 17)
  · exact ⟨c18,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))),by decide +kernel,
      pick (v:=80) hw (fun _ => h80) h150 (by decide +kernel)⟩
  by_cases h250 : CoarseResult 250 (ask 17)
  · exact ⟨c19,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))),by decide +kernel,
      pick (v:=150) hw (fun _ => h150) h250 (by decide +kernel)⟩
  exact ⟨c20,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))),by decide +kernel,
    pick (v:=250) hw (fun _ => h250) (coarse hw 17 (by decide)) (by decide +kernel)⟩

theorem larger (hw : Seed.Noise relaxed) : Better ∨ Choice other := by
  by_cases h11 : CoarseResult 11 (quote 700000)
  · exact Or.inl ⟨w0,List.mem_cons_self,by decide +kernel,
      pick (v:=0) hw (by omega) h11 (by decide +kernel),h11⟩
  by_cases h12 : CoarseResult 12 (quote 700000)
  · exact Or.inl ⟨w1,List.mem_cons_of_mem _ (List.mem_cons_self),by decide +kernel,
      pick (v:=11) hw (fun _ => h11) h12 (by decide +kernel),h12⟩
  by_cases h14 : CoarseResult 14 (quote 700000)
  · exact Or.inl ⟨w2,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)),by decide +kernel,
      pick (v:=12) hw (fun _ => h12) h14 (by decide +kernel),h14⟩
  by_cases h16 : CoarseResult 16 (quote 700000)
  · exact Or.inl ⟨w3,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))),by decide +kernel,
      pick (v:=14) hw (fun _ => h14) h16 (by decide +kernel),h16⟩
  by_cases h18 : CoarseResult 18 (quote 700000)
  · exact Or.inl ⟨w4,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))),by decide +kernel,
      pick (v:=16) hw (fun _ => h16) h18 (by decide +kernel),h18⟩
  by_cases h21 : CoarseResult 21 (quote 700000)
  · exact Or.inl ⟨w5,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))),by decide +kernel,
      pick (v:=18) hw (fun _ => h18) h21 (by decide +kernel),h21⟩
  by_cases h24 : CoarseResult 24 (quote 700000)
  · exact Or.inl ⟨w6,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))),by decide +kernel,
      pick (v:=21) hw (fun _ => h21) h24 (by decide +kernel),h24⟩
  by_cases h28 : CoarseResult 28 (quote 700000)
  · exact Or.inl ⟨w7,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))),by decide +kernel,
      pick (v:=24) hw (fun _ => h24) h28 (by decide +kernel),h28⟩
  by_cases h34 : CoarseResult 34 (quote 700000)
  · exact Or.inl ⟨w8,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))),by decide +kernel,
      pick (v:=28) hw (fun _ => h28) h34 (by decide +kernel),h34⟩
  by_cases h45 : CoarseResult 45 (quote 700000)
  · exact Or.inl ⟨w9,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))),by decide +kernel,
      pick (v:=34) hw (fun _ => h34) h45 (by decide +kernel),h45⟩
  by_cases h65 : CoarseResult 65 (quote 700000)
  · exact Or.inl ⟨w10,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))),by decide +kernel,
      pick (v:=45) hw (fun _ => h45) h65 (by decide +kernel),h65⟩
  by_cases h100 : CoarseResult 100 (quote 700000)
  · exact Or.inl ⟨w11,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))),by decide +kernel,
      pick (v:=65) hw (fun _ => h65) h100 (by decide +kernel),h100⟩
  by_cases h250 : CoarseResult 250 (quote 700000)
  · exact Or.inl ⟨w12,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))),by decide +kernel,
      pick (v:=100) hw (fun _ => h100) h250 (by decide +kernel),h250⟩
  exact Or.inr ⟨w13,List.mem_cons_self,by decide +kernel,last hw h250 (by decide +kernel)⟩

#print axioms regular
#print axioms larger
end CollatzLocal.Narrow.DensityRoute.Port.DuskSupport
end
