module
public import SpanHarvestResult
public import RouteOpen

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest
open Orchard

set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000


open Summit (Cell)
theorem tideResult {T n : ℕ} (hc : SpanPetal.Masks choice) (geo : Slim.Geometry)
    (hf : Header.Support 50 37 n (Header.Sized T 50))
    (hn : 999983*3^86 ≤ 1000000*n) (i : ℕ) (hi : i < 8745) :
    Lite.Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (book.f i) := by
  have init (i : ℕ) (hi : i ≤ 11564) :
      Lite.Valid (Cell (Long.native T (Calendar.Raised.Pass 0)) 1560) (Hail.L18.f i) := by
    have q := DuskSupport.reach (a:=Hail.family) (y:=Hail.added) geo hf hn rfl Hail.entries
      certified.shapes Hail.longRows (j:=i) (by change i < 1627+9938; omega)
    exact q
  exact SpanPetal.derive checks (Summit.advance _ 1560) (SpanPetal.route hc _) init hi

#print axioms tideResult
end CollatzLocal.Narrow.DensityRoute.Port.SpanHarvest

namespace CollatzLocal.Narrow.DensityRoute.Port.TideStart
open Stage Stage.Physical.Clock.Shift.Amber
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
open Opening (failures_card route physical route_outside)
open Summit (Cell)
open Long (native mem_preface)
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 2000000

private theorem scale {t n p a b j l : ℕ} (hp : p ≠ 0) (hr : a^p ≤ b^p * 2^j)
    (h : t^p * 2^(j+l*p) ≤ n^p) : t*(a*2^l) ≤ n*b := by
  apply (Nat.pow_le_pow_iff_left hp).mp
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)).trans ?_
  rw [mul_assoc (b^p), ← pow_add, mul_comm (b^p), ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

variable {a l j w : ℕ}
theorem scaled_card {t n : ℕ}
    (ha : (100000000:ℕ)^65536 ≤ a^65536*2^j)
    (h : t^65536 * 2^(j+l*65536) ≤ n^65536) :
    t*(100000000*2^l) ≤ n*a :=
  scale (by decide : (65536:ℕ) ≠ 0) ha h

theorem rational_card {i k m : ℕ} {E : Finset ℕ}
    (ha : (100000000:ℕ)^65536 ≤ a^65536*2^j)
    (hm : 0 < m) (hE : E.card ≤ i + k)
    (hi : i^65536 * 2^(j+l*65536) ≤ (3^(m-1))^65536)
    (hj : k^65536 * 2^(j+l*65536) ≤ (3^(m-1))^65536) :
    Stage.fraction m E ≤ a/(100000000*2^l) := by
  have v1 := scaled_card ha hi
  have v2 := scaled_card ha hj
  clear hi hj
  have v : (3 * E.card) * (100000000*2^l) ≤ a * (2 * 3^m) := by
    rw [show 3^m = (3:ℕ) * 3^(m-1) by rw [← pow_succ', show m-1+1 = m by omega]]
    calc
      _ = 3 * (E.card * (100000000 * 2^l)) := mul_assoc _ _ _
      _ ≤ 3 * ((i+k) * (100000000 * 2^l)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hE)
      _ ≤ 3 * (3^(m-1)*a + 3^(m-1)*a) := by rw [add_mul]; exact Nat.mul_le_mul_left _ (Nat.add_le_add v1 v2)
      _ = _ := by ring
  unfold Stage.fraction
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast v


variable {T b x d : ℕ} {good : ℕ → Prop}

theorem blocks
    (h : Routed (native T good) 1610 481 (60*37+8*b) x) (hx : 0 < x)
    (hc : 60*37 + 8*b + T = w) :
    ∃ v : BWord, (v.length = w ∧ ones v = 531) ∧ BValid (x:ℚ) v ∧
      clockSrc x v % 3^37 = 231286882018804460 ∧ good (clockSrc x v % 3^1560) := by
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
    (ha : (100000000:ℕ)^65536 ≤ a^65536*2^j)
    (hd : j+l*65536 ≤ d)
    (hc : 60*37 + 8*b + T = w) :
    ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      Stage.fraction 2091 E ≤ a/(100000000*2^l) ∧ (∀ y, Stage.Target E y → ∃ v : BWord,
        (v.length = w ∧ ones v = 531) ∧ BValid (y:ℚ) v ∧
          clockSrc y v % 3^37 = 231286882018804460 ∧ good (clockSrc y v % 3^1560)) := by
  let f := Opening.failures (native T good) 1610 481 (60*37+8*b)
  have h' : Cell (native T good) 1560 37 b (j+l*65536) := Deficit.mono h (by decide) le_rfl hd
  have hsub (i : ℕ) (hi : i < 3) : f i ⊆ range (3^2091) :=
    Opening.failures_sub _ 1610 481 _ (by decide) hi
  refine ⟨f 1 ∪ f 2,union_subset (hsub 1 (by decide)) (hsub 2 (by decide)),?_,?_⟩
  · refine rational_card (l:=l) ha (by decide)
      ((card_union_le _ _).trans (Nat.add_le_add (failures_card _ 1610 481 _ 1)
        (failures_card _ 1610 481 _ 2))) ?_ ?_
    · exact h' 1 (.inl rfl)
    · exact h' 2 (.inr rfl)
  · rintro y ⟨he,hu,hy⟩
    exact blocks (route_outside _ 1610 481 _ (by decide) hu he) hy hc


#print axioms opening
end CollatzLocal.Narrow.DensityRoute.Port.TideStart
end
