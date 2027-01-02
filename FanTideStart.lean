module
public import FanTideStartScale
public import FanTideStartPatch
public import FanTideStartCommon
public import RouteOpen
public import SpanEvidence
public import DuskHeaderPlans
public import DuskJoin
public import D37DeltaIceHeaderFull66
public import D37SlimProfiles
public import Cusp9Book
public import Cusp10Book
public import Cusp18Book
public import Dusk11Book
public import Dusk18Book
public import Dusk24Book
public import Dusk29Book
public import Dusk34Book

/-! Two adaptive comparisons giving five entry points at 3762 trits. -/
@[expose] public section
namespace CollatzInterval
open CollatzLocal.Fold.Header.Cusp.Pages
open CollatzLocal CollatzLocal.Narrow.DensityRoute.Port
open CollatzLocal.Fold.Header.Dusk CollatzLocal.Fold.Header.Dusk.Pages
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 700000

theorem tide_source {b d : ℕ} (i : ℕ) (hi : i < 8763)
    (hk : Lite.K (TidePatch.extended.f i) ≤ 37)
    (hb : Lite.B (TidePatch.extended.f i) ≤ b + 3*(37-Lite.K (TidePatch.extended.f i)))
    (hd : d ≤ Lite.D (TidePatch.extended.f i)) :
    Summit.Cell (Long.native 2022 (Calendar.Raised.Pass 0)) 1560 37 b d := by
  have seed0 : _root_.CollatzLocal.Fold.Header.Full 66 8 18 := Ice.Header.full
  have hs := _root_.CollatzLocal.Fold.Header.Dusk.five (K:=136) (bad:=11619392758165821907604599113)
    (d1:=240) (d2:=310) (d3:=425) (d4:=690) (d5:=835) seed0
    (Covered.certified (r:=7) (by decide) record11)
    (Covered.certified (r:=9) (by decide) record18)
    (Covered.certified (r:=10) (by decide) record24)
    (Covered.certified (r:=10) (by decide) record29)
    (Covered.certified (r:=11) (by decide) record34)
    (by decide +kernel) (by decide +kernel)
  have hc : SpanPetal.Masks SpanHarvest.choice := SpanLean.masks packet9 packet10 packet18
  have ht := SpanHarvest.tideResult (T:=2022) hc Slim.profiles hs (by decide +kernel)
  have full := TidePatch.derive (Summit.advance _ 1560) (SpanPetal.route hc _) ht hi
  exact Summit.advance _ _ full hk hb hd

#print axioms tide_source
end CollatzInterval

namespace CollatzLocal.Narrow.DensityRoute.Port.TideStart
open Stage Stage.Physical.Clock.Shift.Amber
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
open Opening (failures_card route physical route_outside)
open Summit (Cell)
open Long (native mem_preface)
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 2000000

theorem ready (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      (∀ y, Stage.Target E y → ∃ v : BWord,
        (v.length = 15842 ∧ ones v = 531) ∧ BValid (y:ℚ) v ∧
          clockSrc y v % 3^37 = 231286882018804460 ∧
            Calendar.Raised.Pass 0 (clockSrc y v % 3^1560)) ∧
      Stage.Physical.Clock.Shift.Gate.Code.Progress (Stage.Target E) 3762 4864 1671 4899 118 22 (1 / 2^90) := by
  have cell : Summit.Cell (Long.native 2022 (Calendar.Raised.Pass 0)) 1560 37 1450 1496650 :=
    CollatzInterval.tide_source 8749 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have step : (100000000:ℕ)^65536 ≤ 55978059^65536*2^54858 := by decide +kernel
  obtain ⟨E,hs,hf,hw⟩ := opening (w:=15842) (l:=22) cell step (by decide) (by decide)
  exact ⟨E,hs,hw,Stage.Physical.Clock.Shift.Gate.Code.Melt.TideStart.D90.transfer hf h⟩

#print axioms ready

theorem ready94 (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      (∀ y, Stage.Target E y → ∃ v : BWord,
        (v.length = 16338 ∧ ones v = 531) ∧ BValid (y:ℚ) v ∧
          clockSrc y v % 3^37 = 231286882018804460 ∧
            Calendar.Raised.Pass 0 (clockSrc y v % 3^1560)) ∧
      Stage.Physical.Clock.Shift.Gate.Code.Progress (Stage.Target E) 3762 4864 1671 4899 118 22 (1 / 2^94) := by
  have cell : Summit.Cell (Long.native 2022 (Calendar.Raised.Pass 0)) 1560 37 1512 1562186 :=
    CollatzInterval.tide_source 8750 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have step : (100000000:ℕ)^65536 ≤ 55978059^65536*2^54858 := by decide +kernel
  obtain ⟨E,hs,hf,hw⟩ := opening (w:=16338) (l:=23) cell step (by decide) (by decide)
  exact ⟨E,hs,hw,Stage.Physical.Clock.Shift.Gate.Code.Melt.TideStart.D94.transfer hf h⟩

#print axioms ready94

theorem ready95 (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      (∀ y, Stage.Target E y → ∃ v : BWord,
        (v.length = 16586 ∧ ones v = 531) ∧ BValid (y:ℚ) v ∧
          clockSrc y v % 3^37 = 231286882018804460 ∧
            Calendar.Raised.Pass 0 (clockSrc y v % 3^1560)) ∧
      Stage.Physical.Clock.Shift.Gate.Code.Progress (Stage.Target E) 3762 4792 1671 4899 118 22 (1 / 2^95) := by
  have cell : Summit.Cell (Long.native 2022 (Calendar.Raised.Pass 0)) 1560 37 1543 1594901 :=
    CollatzInterval.tide_source 8744 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have step : (100000000:ℕ)^65536 ≤ 39604660^65536*2^87573 := by decide +kernel
  obtain ⟨E,hs,hf,hw⟩ := opening (w:=16586) (l:=23) cell step (by decide) (by decide)
  exact ⟨E,hs,hw,Stage.Physical.Clock.Shift.Gate.Code.Melt.TideStart.D95.transfer hf h⟩

#print axioms ready95

theorem ready96 (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      (∀ y, Stage.Target E y → ∃ v : BWord,
        (v.length = 16586 ∧ ones v = 531) ∧ BValid (y:ℚ) v ∧
          clockSrc y v % 3^37 = 231286882018804460 ∧
            Calendar.Raised.Pass 0 (clockSrc y v % 3^1560)) ∧
      Stage.Physical.Clock.Shift.Gate.Code.Progress (Stage.Target E) 3762 4864 1671 4899 118 22 (1 / 2^96) := by
  have cell : Summit.Cell (Long.native 2022 (Calendar.Raised.Pass 0)) 1560 37 1543 1594901 :=
    CollatzInterval.tide_source 8744 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have step : (100000000:ℕ)^65536 ≤ 79209319^65536*2^22037 := by decide +kernel
  obtain ⟨E,hs,hf,hw⟩ := opening (w:=16586) (l:=24) cell step (by decide) (by decide)
  exact ⟨E,hs,hw,Stage.Physical.Clock.Shift.Gate.Code.Melt.TideStart.D96.transfer hf h⟩

#print axioms ready96

theorem ready100 (h : Stage.Physical.Clock.Shift.Gate.Conditions) :
    ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      (∀ y, Stage.Target E y → ∃ v : BWord,
        (v.length = 17298 ∧ ones v = 531) ∧ BValid (y:ℚ) v ∧
          clockSrc y v % 3^37 = 231286882018804460 ∧
            Calendar.Raised.Pass 0 (clockSrc y v % 3^1560)) ∧
      Stage.Physical.Clock.Shift.Gate.Code.Progress (Stage.Target E) 3762 4864 1671 4899 118 22 (1 / 2^100) := by
  have cell : Summit.Cell (Long.native 2022 (Calendar.Raised.Pass 0)) 1560 37 1632 1660437 :=
    CollatzInterval.tide_source 8762 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have step : (100000000:ℕ)^65536 ≤ 79209319^65536*2^22037 := by decide +kernel
  obtain ⟨E,hs,hf,hw⟩ := opening (w:=17298) (l:=25) cell step (by decide) (by decide)
  exact ⟨E,hs,hw,Stage.Physical.Clock.Shift.Gate.Code.Melt.TideStart.D100.transfer hf h⟩

#print axioms ready100

/-- Exact trit deficit and a simultaneous bound on the sum of the comparison
charge and the cost of the 531-mark suffix. -/
def Menu (d p : ℕ) : Prop :=
  (d = 90 ∧ 19865 ≤ p) ∨ (d = 94 ∧ 20361 ≤ p) ∨ (d = 95 ∧ 20537 ≤ p) ∨
  (d = 96 ∧ 20609 ≤ p) ∨ (d = 100 ∧ 21321 ≤ p)

theorem priced (h : Stage.Physical.Clock.Shift.Gate.Conditions) {d p : ℕ}
    (hp : Menu d p) :
    ∃ F L : ℕ, F + L ≤ p + 841 ∧ ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      (∀ y, Stage.Target E y → ∃ v : BWord,
        (v.length = L ∧ ones v = 531) ∧ BValid (y:ℚ) v ∧
          clockSrc y v % 3^37 = 231286882018804460 ∧
            Calendar.Raised.Pass 0 (clockSrc y v % 3^1560)) ∧
      Stage.Physical.Clock.Shift.Gate.Code.Progress (Stage.Target E) 3762 F 1671 4899 118 22 (1 / 2^d) := by
  rcases hp with ⟨rfl,ha⟩|⟨rfl,ha⟩|⟨rfl,ha⟩|⟨rfl,ha⟩|⟨rfl,ha⟩
  · exact ⟨4864,15842,by omega,ready h⟩
  · exact ⟨4864,16338,by omega,ready94 h⟩
  · exact ⟨4792,16586,by omega,ready95 h⟩
  · exact ⟨4864,16586,by omega,ready96 h⟩
  · exact ⟨4864,17298,by omega,ready100 h⟩

theorem suffix_scale : (2:ℕ)^841 ≤ 3^531 := by decide +kernel

#print axioms priced
#print axioms suffix_scale
end CollatzLocal.Narrow.DensityRoute.Port.TideStart
end
