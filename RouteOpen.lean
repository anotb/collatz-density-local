module
public import D37DeltaIceMeltEntry
public import RouteWord
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.RouteOpen
open Stage Stage.Physical.Clock.Shift.Amber
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
open Opening (failures_card)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000
open Summit (Cell)
open Long (native mem_preface)
open Opening (route physical route_outside)
open MeltCredit (rational_card beginPrice)
variable {T b p x d : ℕ} {good : ℕ → Prop}

theorem blocks
    (h : Routed (native T good) 1610 481 (60*37+8*b) x) (hx : 0 < x)
    (hc : 60*37 + 8*b + T = 16221+p) :
    ∃ v : BWord, RouteWord.TerminalWord p good x v := by
  obtain ⟨u,hl,ho,hp,hy,hb⟩ := route h hx
  obtain ⟨v,hv,z,hz,hd,ok,hm⟩ := (mem_preface.mp hb).2
  have ht : numerator v + 3 ^ ones v * z ≡ 2 ^ v.length * clockSrc x u
      [MOD 3 ^ (1560 + ones v)] := by
    rw [hv.1,hv.2]
    exact hm.trans ((Nat.mod_modEq _ _).mul_left _)
  obtain ⟨ha,_,hs⟩ := physical hy hz ht
  obtain ⟨hv',he⟩ := extend_word hx hp ha
  refine ⟨u ++ v,⟨?_,?_⟩,hv',?_⟩
  · rw [List.length_append,hl,hv.1,hc]
  · rw [ones_append,ho,hv.2]
  · rw [he,← Nat.mod_mod_of_dvd (clockSrc (clockSrc x u) v) (pow_dvd_pow 3 (by decide : 37 ≤ 1560)),hs]
    exact ⟨hd,ok⟩

theorem opening
    (h : Cell (native T good) 1560 37 b d)
    (hd : 1594668 ≤ d)
    (hc : 60*37 + 8*b + T = 16221+p) :
    ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      Stage.fraction 2091 E ≤ beginPrice ∧ RouteWord.Suffixes p E good := by
  let f := Opening.failures (native T good) 1610 481 (60*37+8*b)
  have h' : Cell (native T good) 1560 37 b 1594668 := Deficit.mono h (by decide) le_rfl hd
  have hsub (i : ℕ) (hi : i < 3) : f i ⊆ range (3^2091) :=
    Opening.failures_sub _ 1610 481 _ (by decide) hi
  refine ⟨f 1 ∪ f 2,union_subset (hsub 1 (by decide)) (hsub 2 (by decide)),?_,?_⟩
  · refine rational_card (by decide)
      ((card_union_le _ _).trans (Nat.add_le_add (failures_card _ 1610 481 _ 1)
        (failures_card _ 1610 481 _ 2))) ?_ ?_
    · exact h' 1 (.inl rfl)
    · exact h' 2 (.inr rfl)
  · rintro y ⟨he,hu,hy⟩
    exact blocks (route_outside _ 1610 481 _ (by decide) hu he) hy hc


#print axioms opening
end CollatzLocal.Narrow.DensityRoute.Port.RouteOpen
end
