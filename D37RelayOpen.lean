module
public import D37LongOpen
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.RelayCount
open Long Stage
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
open Opening (Cell route physical failures failures_card failures_sub route_outside)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000

def beginCap : ℚ := 732/(1000*2^24)
def endCap : ℚ := 131/(100*2^762)

theorem opening_coefficient : (1000:ℕ)^65536 ≤ 732^65536*2^29536 := by decide +kernel

theorem aggregate :
    next p5 (next p4 (next p3 (next p2 (next p1 beginCap)))) ≤ endCap := by
  decide +kernel

private theorem scale {t n p a b j l : ℕ} (hp : p ≠ 0) (hr : a^p ≤ b^p * 2^j)
    (h : t^p * 2^(j+l*p) ≤ n^p) : t*(a*2^l) ≤ n*b := by
  apply (Nat.pow_le_pow_iff_left hp).mp
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)).trans ?_
  rw [mul_assoc (b^p), ← pow_add, mul_comm (b^p), ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem scaled_card {t n : ℕ} (h : t^65536 * 2^1602400 ≤ n^65536) :
    t*(1000*2^24) ≤ n*732 :=
  scale (l:=24) (by decide : (65536:ℕ) ≠ 0) opening_coefficient h

theorem rational_card {i j m : ℕ} {E : Finset ℕ}
    (hm : 0 < m) (hE : E.card ≤ i + j)
    (hi : i^65536 * 2^1602400 ≤ (3^(m-1))^65536)
    (hj : j^65536 * 2^1602400 ≤ (3^(m-1))^65536) :
    Stage.fraction m E ≤ beginCap := by
  have v1 := scaled_card hi
  have v2 := scaled_card hj
  clear hi hj
  have v : (3 * E.card) * (1000*2^24) ≤ 732 * (2 * 3^m) := by
    rw [show 3^m = (3:ℕ) * 3^(m-1) by rw [← pow_succ', show m-1+1 = m by omega]]
    calc
      _ = 3 * (E.card * (1000 * 2^24)) := mul_assoc _ _ _
      _ ≤ 3 * ((i+j) * (1000 * 2^24)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hE)
      _ ≤ 3 * (3^(m-1)*732 + 3^(m-1)*732) := by rw [add_mul]; exact Nat.mul_le_mul_left _ (Nat.add_le_add v1 v2)
      _ = _ := by ring
  unfold Stage.fraction beginCap
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast v

variable {T b p x d : ℕ} {good : ℕ → Prop}

theorem opening
    (h : Cell (native T good) 1560 37 b d)
    (hd : 1602400 ≤ d)
    (hc : 78*37 + 12*b + T = 17757+p) :
    ∃ E : Finset ℕ, E ⊆ range (3^2091) ∧
      Stage.fraction 2091 E ≤ beginCap ∧ Long.Suffixes p E good := by
  let f := Opening.failures (native T good) 1610 481 (78*37+12*b)
  have h' : Cell (native T good) 1560 37 b 1602400 := h.mono le_rfl hd
  have hsub (i : ℕ) (hi : i < 3) : f i ⊆ range (3^2091) :=
    Opening.failures_sub _ 1610 481 _ (by decide) hi
  refine ⟨f 1 ∪ f 2,union_subset (hsub 1 (by decide)) (hsub 2 (by decide)),?_,?_⟩
  · refine rational_card (by decide)
      ((card_union_le _ _).trans (Nat.add_le_add (failures_card _ 1610 481 _ 1)
        (failures_card _ 1610 481 _ 2))) ?_ ?_
    · exact h' 1 (.inl rfl)
    · exact h' 2 (.inr rfl)
  · rintro y ⟨he,hu,hy⟩
    exact Long.blocks (route_outside _ 1610 481 _ (by decide) hu he) hy hc

theorem five {E : Finset ℕ} (hi : fraction 2091 E ≤ beginCap)
    (s : Comparisons (Target E)) :
    ∃ B : Finset ℕ, fraction 8972 B ≤ endCap ∧
      Stage.Except (Target E) B 8972 19797 6881 20410 287 55 := by
  have h0 : Track (Target E) 2091 0 0 0 0 0 beginCap := ⟨E,hi,start E⟩
  have h1 := Track.pass (p:=p1) h0 s (.inl rfl)
  have h2 := Track.pass (p:=p2) h1 s (.inr (.inl rfl))
  have h3 := Track.pass (p:=p3) h2 s (.inr (.inr (.inl rfl)))
  have h4 := Track.pass (p:=p4) h3 s (.inr (.inr (.inr (.inl rfl))))
  have h5 := Track.pass (p:=p5) h4 s (.inr (.inr (.inr (.inr rfl))))
  obtain ⟨B,hB,hg⟩ := h5
  exact ⟨B,hB.trans aggregate,hg⟩


#print axioms opening
#print axioms aggregate
#print axioms five
end CollatzLocal.Narrow.DensityRoute.Port.RelayCount
end
