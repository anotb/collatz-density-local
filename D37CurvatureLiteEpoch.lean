module
public import D37CurvatureLiteAlong
public import D37ClipLiteLift

/-! Every ascending slot opportunity spends at most its charged
Bellman difference. The comparison includes the full set of marked
and unmarked exits, for arbitrary admissible continuation predicates. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman

open Gauss Finset Clip
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {M : Live} {b : Part} {bs : List Part} {out : ℕ → Prop}
  {t n s H r i j a c : ℕ}

def Win (M : Live) (b : Part) (bs : List Part) (out : ℕ → Prop) (n : ℕ) :=
  ∀ t s H r, t+n=b.e → M (b::bs) t s H → Epoch b.f out s r →
    Expands (shift ((r:ℝ)/1000*alpha n)) (range (2^n)) (Along (Exit M b bs out) t n H)

theorem nil_exit (mach : Machine M) (h : t+n=b.e)
    (hs : M (b::bs) t s H) (ho : out s) :
    Expands (shift ((0:ℝ)/1000*alpha n)) (range (2^n)) (Along (Exit M b bs out) t n H) := by
  rw [zero_div,zero_mul]
  have g := mach.wait hs (n:=n) h.le
  rw [h] at g
  exact idle ⟨s,ho,g⟩

theorem Win.one (mach : Machine M) (prev : Win M b bs out n)
    (hn : 1 ≤ n) (hu : n+1 ≤ 3400) (h : t+(n+1)=b.e)
    (hs : M (b::bs) t s H) (ho : out s)
    (hi : i < b.f.n) (hc : used s i < b.f.v)
    (ha : Epoch b.f out (bump s i) a) (hr : r ≤ a+1000) :
    Expands (shift ((r:ℝ)/1000*alpha (n+1))) (range (2^(n+1)))
      (Along (Exit M b bs out) t (n+1) H) := by
  have es : Epoch b.f out s r := .mono ho hi hc ha hr
  have al := alpha_pos (show n ≤ 3400 by omega)
  rw [Nat.add_comm n 1]
  have sq := alpha_step hn hu
  rw [Nat.add_comm n 1] at sq
  refine liftOne (u:=3^(12-used s i)) (m:=n) (odd3 _) hr al
    (alpha_pos (by omega)) sq ?_ ?_
  · intro p _
    apply Bellman.join (K:=H) (by rfl)
    exact prev _ _ _ _ (by omega) (mach.quiet hs (by omega)) es
  · intro p _ q _ e
    apply Bellman.join (displaced (n:=1) (H:=H) (t:=t) e)
    exact prev _ _ _ _ (by omega) (mach.mark hs (by omega) hi hc) ha

theorem Win.two (hvar : FourVariance) (mach : Machine M) (prev : Win M b bs out n)
    (hv : b.f.v ≤ 13) (hu : n+2 ≤ 3400) (h : t+(n+2)=b.e)
    (hs : M (b::bs) t s H) (ho : out s)
    (hi : i < b.f.n) (hc : used s i < b.f.v)
    (hj : j < b.f.n) (hd : used s j < b.f.v)
    (he : used s i%2 ≠ used s j%2)
    (ha : Epoch b.f out (bump s i) a) (hb : Epoch b.f out (bump s j) c)
    (hl : c ≤ a) (hr : r ≤ c+Bellman.bonus (a-c)) :
    Expands (shift ((r:ℝ)/1000*alpha (n+2))) (range (2^(n+2)))
      (Along (Exit M b bs out) t (n+2) H) := by
  have es : Epoch b.f out s r := .pair ho hi hc hj hd he ha hb hl hr
  have al := alpha_pos (show n ≤ 3400 by omega)
  rw [Nat.add_comm n 2]
  have sq := alpha_pair hu
  rw [Nat.add_comm n 2] at sq
  refine liftTwo hvar (u:=3^(12-used s i)) (v:=3^(12-used s j)) (m:=n)
    (odd3 _) (odd3 _) (opposite (by omega) (by omega) he) hl hr al
    (alpha_pos (by omega)) sq ?_ ?_ ?_
  · intro p _
    apply Bellman.join (K:=H) (by rfl)
    exact prev _ _ _ _ (by omega) (mach.wait hs (n:=2) (by omega)) es
  · intro p _ q _ e
    rcases e with e|e
    · apply Bellman.join (displaced (n:=2) (H:=H) (t:=t) e)
      exact prev _ _ _ _ (by omega) (one_mark mach hs hi hc (by omega)) ha
    · apply Bellman.join (displaced (n:=2) (H:=H) (t:=t) e)
      exact prev _ _ _ _ (by omega) (late_mark mach hs hi hc (by omega)) ha
  · intro p _ q _ e
    apply Bellman.join (displaced (n:=2) (H:=H) (t:=t) e)
    exact prev _ _ _ _ (by omega) (one_mark mach hs hj hd (by omega)) hb

theorem epoch (hvar : FourVariance) (mach : Machine M) (hv : b.f.v ≤ 13)
    (hn : n ≤ 3400) : Win M b bs out n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t s H r h hs e
    match n with
    | 0 =>
      apply full
      intro p hp q hq
      rw [pow_zero] at hp hq
      have hh : M (b::bs) b.e s H := by rwa [←h]
      exact ⟨H,⟨s,e.exit,hh⟩,by rw [show p=q by omega]⟩
    | 1 =>
      cases e with
      | stop ho => simpa only [Nat.cast_zero] using nil_exit mach h hs ho
      | mono ho hi hc ha _ => exact short mach hs h ho hi hc ha.exit
      | pair ho hi hc _ _ _ ha _ _ _ => exact short mach hs h ho hi hc ha.exit
    | k+2 =>
      cases e with
      | stop ho => simpa only [Nat.cast_zero] using nil_exit mach h hs ho
      | mono ho hi hc ha hr =>
        exact Win.one mach (ih (k+1) (by omega) (by omega)) (by omega) hn h hs ho hi hc ha hr
      | pair ho hi hc hj hd he ha hb hl hr =>
        exact Win.two hvar mach (ih k (by omega) (by omega)) hv hn h hs ho hi hc hj hd he ha hb hl hr

#print axioms Win.one
#print axioms Win.two
#print axioms epoch
end CollatzLocal.Narrow.DensityRoute.Port.Bellman
end
end
