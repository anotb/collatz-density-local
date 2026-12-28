module
public import D37OpenCore
public import D37Long
public import D37LongEntrance
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Long
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
open Opening (Cell route physical failures failures_card failures_sub route_outside)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private theorem scale {t n p a b j l : ℕ} (hp : p ≠ 0) (hr : a^p ≤ b^p * 2^j)
    (h : t^p * 2^(j+l*p) ≤ n^p) : t*(a*2^l) ≤ n*b := by
  apply (Nat.pow_le_pow_iff_left hp).mp
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)).trans ?_
  rw [mul_assoc (b^p), ← pow_add, mul_comm (b^p), ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem scaled_card {t n : ℕ} (h : t^65536 * 2^1471031 ≤ n^65536) :
    t*(1000*2^22) ≤ n*734 :=
  scale (l:=22) (by decide : (65536:ℕ) ≠ 0) Stage.opening_coefficient h

theorem rational_card {i j m : ℕ} {E : Finset ℕ}
    (hm : 0 < m) (hE : E.card ≤ i + j)
    (hi : i^65536 * 2^1471031 ≤ (3^(m-1))^65536)
    (hj : j^65536 * 2^1471031 ≤ (3^(m-1))^65536) :
    Stage.fraction m E ≤ Stage.initialCap := by
  have v1 := scaled_card hi
  have v2 := scaled_card hj
  clear hi hj
  have v : (3 * E.card) * (1000*2^22) ≤ 734 * (2 * 3^m) := by
    rw [show 3^m = (3:ℕ) * 3^(m-1) by rw [← pow_succ', show m-1+1 = m by omega]]
    calc
      _ = 3 * (E.card * (1000 * 2^22)) := mul_assoc _ _ _
      _ ≤ 3 * ((i+j) * (1000 * 2^22)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hE)
      _ ≤ 3 * (3^(m-1)*734 + 3^(m-1)*734) := by rw [add_mul]; exact Nat.mul_le_mul_left _ (Nat.add_le_add v1 v2)
      _ = _ := by ring
  unfold Stage.fraction Stage.initialCap
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast v

variable {T b p x d : ℕ} {good : ℕ → Prop}

theorem blocks
    (h : Routed (native T good) 1610 481 (78*37+12*b) x) (hx : 0 < x)
    (hc : 78*37 + 12*b + T = 17757+p) :
    ∃ v : BWord, TerminalWord p good x v := by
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
    (hd : 1471031 ≤ d)
    (hc : 78*37 + 12*b + T = 17757+p) :
    ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      Stage.fraction 2091 E ≤ Stage.initialCap ∧ Suffixes p E good := by
  let f := failures (native T good) 1610 481 (78*37+12*b)
  have h' : Cell (native T good) 1560 37 b 1471031 := h.mono le_rfl hd
  have hsub (i : ℕ) (hi : i < 3) : f i ⊆ range (3^2091) :=
    failures_sub _ 1610 481 _ (by decide) hi
  refine ⟨f 1 ∪ f 2,union_subset (hsub 1 (by decide)) (hsub 2 (by decide)),?_,?_⟩
  · refine rational_card (by decide)
      ((card_union_le _ _).trans (Nat.add_le_add (failures_card _ 1610 481 _ 1)
        (failures_card _ 1610 481 _ 2))) ?_ ?_
    · exact h' 1 (.inl rfl)
    · exact h' 2 (.inr rfl)
  · rintro y ⟨he,hu,hy⟩
    exact blocks (route_outside _ 1610 481 _ (by decide) hu he) hy hc

theorem estimate {X : Finset ℕ} {pay v : ℕ → ℝ} {expense : ℕ}
    (hw : Power) (h : Source.Construction X pay v) (hv : Prune.Envelope X v)
    (hd : ∀ E, Stage.fraction 2091 E ≤ Stage.initialCap → Stage.Comparisons (Stage.Target E))
    (hx : Cell (native 17779 good) 1560 37 2076 1473773)
    (ht : TerminalVisits good 91261 91652 expense)
    (he : expense ≤ 31773) (N : ℕ) :
    ⌊(1/2^(65399 : ℕ) : ℚ)*N⌋₊ ≤ (clockBand N).card := by
  obtain ⟨E,_,hb,hc⟩ := opening (p:=27820) hx (by decide) (by decide)
  exact join hw h hv hb (hd _ hb) hc ht (by decide) he N

#print axioms blocks
#print axioms opening
#print axioms estimate

end CollatzLocal.Narrow.DensityRoute.Port.Long
end
