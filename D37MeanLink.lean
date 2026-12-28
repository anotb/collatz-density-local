module
public import D37MeanFrame

/-! Equality certificates compose at an arbitrary intermediate date. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 6000

theorem next (s : Nat → Nat) (t d c : Nat) :
    node grid s t (d+1) c =
    if c < M then update (node grid s t d) (t-(d+1)) (grid c) else 0 := by
  cases c <;> rfl

theorem after {t d : Nat} (ht : t ≤ 588) (hd : d ≤ t) :
    node grid (actual t) t d = actual (t-d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext c
    rw [next,ih (by omega)]
    unfold actual
    rw [show 588-(t-(d+1)) = 588-(t-d)+1 by omega,next,
      show 588-(588-(t-d)+1)=t-(d+1) by omega]

theorem outside {t c : Nat} (hc : M ≤ c) : actual t c = 0 := by
  unfold actual
  cases (588-t) with
  | zero => rfl
  | succ d => rw [next,ite_eq_right (by omega)]

theorem stitch {t d : Nat} {source : Nat → Nat} (ht : t ≤ 588) (hd : d ≤ t)
    (h : actual t = source) (P : Bundle)
    (he : ∀ i < M, Connect source (P.val (t-d)) t d (0+i)) :
    actual (t-d) = P.val (t-d) := by
  funext i
  by_cases hi : i < M
  · rw [← after ht hd,h]
    simpa only [Connect,Nat.zero_add] using he i hi
  have hi' : M ≤ i := by omega
  rw [outside hi',Bundle.val,ite_eq_left hi']

theorem forward {t c : Nat} (ht : t < 588) (hc : c < M) :
    actual t c = update (actual (t+1)) t (grid c) := by
  have hh := after (t:=t+1) (d:=1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hh
  rw [← hh,next,ite_eq_left hc]
  rfl

#print axioms after
#print axioms stitch
#print axioms forward
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
